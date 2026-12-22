use super::Graph;
use std::collections::HashMap;

/// Gabow's path-based DFS. Returns reachable components in sink-first order.
pub fn strongly_connected_components<G: Graph>(
    graph: &G,
    root: G::Node,
) -> impl Iterator<Item = Vec<G::Node>> {
    let mut stack = vec![(root, graph.successors(root))];
    let mut active = vec![root];
    let mut roots = vec![0];
    // Active stack positions double as discovery order. None marks completed nodes.
    let mut positions = HashMap::from([(root, Some(0))]);
    let mut components = Vec::new();
    while let Some((node, edges)) = stack.last_mut() {
        if let Some(next) = edges.next() {
            match positions.get(&next).copied() {
                None => {
                    positions.insert(next, Some(active.len()));
                    roots.push(active.len());
                    active.push(next);
                    stack.push((next, graph.successors(next)));
                }
                Some(Some(index)) => {
                    while roots.last().is_some_and(|&r| r > index) {
                        roots.pop();
                    }
                }
                Some(None) => {}
            }
        } else {
            if let Some(&start) = roots.last()
                && active[start] == *node
            {
                roots.pop();
                let component = active.split_off(start);
                for member in &component {
                    positions.insert(*member, None);
                }
                components.push(component);
            }
            stack.pop();
        }
    }
    components.into_iter()
}
