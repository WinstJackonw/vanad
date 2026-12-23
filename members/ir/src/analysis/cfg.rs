use crate::{BlockArgument, BlockRef, Edge, Function, Terminator, Value};
use hashbrown::HashMap;
use vanad_support::graph::{Graph, InverseGraph};

impl<'c> Terminator<'c> {
    pub fn successor(&self, i: usize) -> Option<&Edge<'c>> {
        match self {
            Self::Branch(e) if i == 0 => Some(e),
            Self::Conditional { yes, no, .. } => match i {
                0 => Some(yes),
                1 => Some(no),
                _ => None,
            },
            Self::Switch { default, cases, .. } => {
                if i == 0 {
                    Some(default)
                } else {
                    cases.get(i - 1).map(|(_, e)| e)
                }
            }
            _ => None,
        }
    }
}
impl<'c> Graph for Function<'c> {
    type Node = BlockRef<'c>;
    fn successors(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + '_ {
        let term = node.terminator();
        (0..).map_while(move |i| term.successor(i).map(|e| e.destination))
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IncomingEdge<'c> {
    pub source: BlockRef<'c>,
    pub successor_index: u32,
}
#[derive(Default)]
pub struct ControlFlowGraph<'c> {
    predecessors: HashMap<BlockRef<'c>, Vec<IncomingEdge<'c>>>,
}
impl<'c> ControlFlowGraph<'c> {
    pub fn new(f: &Function<'c>) -> Self {
        let mut cfg = Self::default();
        for &b in f.blocks() {
            for (i, dest) in f.successors(b).enumerate() {
                cfg.predecessors
                    .entry(dest)
                    .or_default()
                    .push(IncomingEdge {
                        source: b,
                        successor_index: i.try_into().unwrap(),
                    });
            }
        }
        cfg
    }
    pub fn incoming_edges(&self, node: BlockRef<'c>) -> &[IncomingEdge<'c>] {
        self.predecessors.get(&node).map_or(&[], Vec::as_slice)
    }
    pub fn graph<'a>(&'a self, function: &'a Function<'c>) -> CfgGraph<'a, 'c> {
        CfgGraph {
            cfg: self,
            function,
        }
    }
}
pub struct CfgGraph<'a, 'c> {
    cfg: &'a ControlFlowGraph<'c>,
    function: &'a Function<'c>,
}
impl<'c> Graph for CfgGraph<'_, 'c> {
    type Node = BlockRef<'c>;
    fn successors(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + '_ {
        self.function.successors(node)
    }
}
impl InverseGraph for CfgGraph<'_, '_> {
    fn predecessors(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + '_ {
        self.cfg.incoming_edges(node).iter().map(|e| e.source)
    }
}
impl<'c> CfgGraph<'_, 'c> {
    pub fn incoming_values(
        &self,
        arg: BlockArgument<'c>,
    ) -> impl Iterator<Item = (IncomingEdge<'c>, Value<'c>)> + '_ {
        self.cfg
            .incoming_edges(arg.block())
            .iter()
            .map(move |&edge| {
                let term = edge.source.terminator();
                (
                    edge,
                    term.successor(edge.successor_index as usize)
                        .unwrap()
                        .arguments[arg.index()],
                )
            })
    }
}
