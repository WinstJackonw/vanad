//! Dominator tree over the entry-reachable blocks of a function.
use super::ControlFlowGraph;
use crate::{BlockRef, Function};
use hashbrown::HashMap;
use vanad_support::graph::reverse_post_order;

/// Immediate dominators of every block reachable from the entry block.
///
/// Blocks are numbered in reverse post order. Unreachable blocks have no node:
/// queries about them never report dominance and expose no children.
pub struct DominatorTree<'c> {
    blocks: Vec<BlockRef<'c>>,
    index: HashMap<BlockRef<'c>, usize>,
    nodes: Vec<DomTreeNode>,
}

struct DomTreeNode {
    idom: usize,
    children: Vec<usize>,
    dfs_in: usize,
    dfs_out: usize,
}

impl<'c> DominatorTree<'c> {
    /// Computes immediate dominators with the Cooper–Harvey–Kennedy iteration.
    pub fn new(f: &Function<'c>, cfg: &ControlFlowGraph<'c>) -> Self {
        let blocks: Vec<BlockRef<'c>> = reverse_post_order(f, f.entry()).collect();
        let count = blocks.len();
        let index: HashMap<BlockRef<'c>, usize> = blocks.iter().copied().zip(0..).collect();
        let predecessors: Vec<Vec<usize>> = blocks
            .iter()
            .map(|&block| {
                cfg.incoming_edges(block)
                    .iter()
                    .filter_map(|edge| index.get(&edge.source).copied())
                    .collect()
            })
            .collect();

        // Parent indices decrease in RPO for every non-root node.
        let mut idom = vec![usize::MAX; count];
        idom[0] = 0;
        loop {
            let mut changed = false;
            for (block, preds) in predecessors.iter().enumerate().skip(1) {
                let mut known = preds
                    .iter()
                    .copied()
                    .filter(|&pred| idom[pred] != usize::MAX);
                // A reachable non-entry block always has a processed predecessor.
                let mut parent = known.next().unwrap();
                for mut pred in known {
                    while parent != pred {
                        if parent > pred {
                            parent = idom[parent];
                        } else {
                            pred = idom[pred];
                        }
                    }
                }
                changed |= idom[block] != parent;
                idom[block] = parent;
            }
            if !changed {
                break;
            }
        }

        let mut nodes: Vec<DomTreeNode> = idom
            .iter()
            .map(|&parent| DomTreeNode {
                idom: parent,
                children: Vec::new(),
                dfs_in: 0,
                dfs_out: 0,
            })
            .collect();
        for (block, &parent) in idom.iter().enumerate().skip(1) {
            nodes[parent].children.push(block);
        }

        // Euler-tour intervals make dominance queries O(1). Use an explicit
        // stack so deep CFGs cannot overflow the call stack.
        let mut timer = 0;
        let mut work = vec![(0usize, false)];
        while let Some((block, exiting)) = work.pop() {
            timer += 1;
            if exiting {
                nodes[block].dfs_out = timer;
            } else {
                nodes[block].dfs_in = timer;
                work.push((block, true));
                work.extend(
                    nodes[block]
                        .children
                        .iter()
                        .rev()
                        .map(|&child| (child, false)),
                );
            }
        }

        Self {
            blocks,
            index,
            nodes,
        }
    }

    /// The entry block, which is the root of the dominator tree.
    pub fn root(&self) -> BlockRef<'c> {
        self.blocks[0]
    }

    pub fn is_reachable(&self, block: BlockRef<'c>) -> bool {
        self.index.contains_key(&block)
    }

    /// Returns `None` for the entry block and for unreachable blocks.
    pub fn immediate_dominator(&self, block: BlockRef<'c>) -> Option<BlockRef<'c>> {
        let &i = self.index.get(&block)?;
        (i != 0).then(|| self.blocks[self.nodes[i].idom])
    }

    /// Every block dominates itself. Unreachable blocks are dominated by nothing,
    /// including themselves.
    pub fn dominates(&self, a: BlockRef<'c>, b: BlockRef<'c>) -> bool {
        let (Some(&ia), Some(&ib)) = (self.index.get(&a), self.index.get(&b)) else {
            return false;
        };
        let a = &self.nodes[ia];
        let b = &self.nodes[ib];
        a.dfs_in <= b.dfs_in && b.dfs_out <= a.dfs_out
    }

    pub fn strictly_dominates(&self, a: BlockRef<'c>, b: BlockRef<'c>) -> bool {
        a != b && self.dominates(a, b)
    }

    /// Immediate children in the dominator tree, ordered by reverse post order.
    /// Unreachable blocks have no children.
    pub fn children(&self, block: BlockRef<'c>) -> impl Iterator<Item = BlockRef<'c>> + '_ {
        let children: &[usize] = self
            .index
            .get(&block)
            .map_or(&[], |&i| self.nodes[i].children.as_slice());
        children.iter().map(|&child| self.blocks[child])
    }

    /// Entry-reachable blocks in reverse post order, starting with the root.
    pub fn reverse_post_order(&self) -> &[BlockRef<'c>] {
        &self.blocks
    }
}
