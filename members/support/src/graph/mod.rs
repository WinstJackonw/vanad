mod dfs;
mod scc;
pub use dfs::*;
pub use scc::*;

pub trait Graph {
    type Node: Copy + Eq + std::hash::Hash;
    fn successors(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + '_;
}
pub trait InverseGraph: Graph {
    fn predecessors(&self, node: Self::Node) -> impl Iterator<Item = Self::Node> + '_;
}
pub struct Inverse<'a, G>(&'a G);
pub fn inverse<G: InverseGraph>(graph: &G) -> Inverse<'_, G> {
    Inverse(graph)
}
impl<G: InverseGraph> Graph for Inverse<'_, G> {
    type Node = G::Node;
    fn successors(&self, node: G::Node) -> impl Iterator<Item = G::Node> + '_ {
        self.0.predecessors(node)
    }
}
impl<G: InverseGraph> InverseGraph for Inverse<'_, G> {
    fn predecessors(&self, node: G::Node) -> impl Iterator<Item = G::Node> + '_ {
        self.0.successors(node)
    }
}
