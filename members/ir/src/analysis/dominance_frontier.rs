//! Dominance frontier over entry-reachable blocks.
use super::DominatorTree;
use crate::{BlockRef, Function};
use hashbrown::HashMap;
use vanad_support::graph::Graph;

/// Cached dominance frontiers. Built only when a pass asks for them because the
/// complete frontier can take quadratic space even though the dominator tree is
/// much smaller.
pub struct DominanceFrontier<'c> {
    blocks: Vec<Vec<BlockRef<'c>>>,
    index: HashMap<BlockRef<'c>, usize>,
}

impl<'c> DominanceFrontier<'c> {
    pub fn new(f: &Function<'c>, dom: &DominatorTree<'c>) -> Self {
        let rpo = dom.reverse_post_order();
        let index: HashMap<BlockRef<'c>, usize> = rpo.iter().copied().zip(0..).collect();
        let mut frontier: Vec<Vec<BlockRef<'c>>> = vec![Vec::new(); rpo.len()];
        let mut marks = vec![usize::MAX; rpo.len()];
        for i in (0..rpo.len()).rev() {
            let block = rpo[i];
            let mut joins = Vec::new();
            let successors = f.successors(block).chain(
                dom.children(block)
                    .flat_map(|child| frontier[index[&child]].iter().copied()),
            );
            for join in successors {
                // CHK keeps `idom[root] = root` internally, while the public
                // query reports `None` for the root.
                let dominated = match dom.immediate_dominator(join) {
                    Some(parent) => parent == block,
                    None => join == block,
                };
                if dominated {
                    continue;
                }
                let j = index[&join];
                if marks[j] != i {
                    marks[j] = i;
                    joins.push(join);
                }
            }
            frontier[i] = joins;
        }
        Self {
            blocks: frontier,
            index,
        }
    }

    /// Blocks in the dominance frontier of `block`. Unreachable blocks have an
    /// empty frontier.
    pub fn frontier(&self, block: BlockRef<'c>) -> &[BlockRef<'c>] {
        self.index
            .get(&block)
            .map_or(&[], |&i| self.blocks[i].as_slice())
    }
}
