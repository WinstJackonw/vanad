use super::Graph;
use std::collections::HashSet;

// quick implementation
fn walk<G: Graph>(graph: &G, root: G::Node, post: bool) -> Vec<G::Node> {
    let mut seen = HashSet::from([root]);
    let mut stack = vec![(root, graph.successors(root))];
    let mut order = Vec::new();
    if !post {
        order.push(root)
    }
    while let Some((node, edges)) = stack.last_mut() {
        if let Some(next) = edges.next() {
            if seen.insert(next) {
                if !post {
                    order.push(next)
                }
                stack.push((next, graph.successors(next)));
            }
        } else {
            if post {
                order.push(*node)
            }
            stack.pop();
        }
    }
    order
}
pub fn depth_first<G: Graph>(graph: &G, root: G::Node) -> impl Iterator<Item = G::Node> {
    walk(graph, root, false).into_iter()
}
pub fn post_order<G: Graph>(graph: &G, root: G::Node) -> impl DoubleEndedIterator<Item = G::Node> {
    walk(graph, root, true).into_iter()
}
pub fn reverse_post_order<G: Graph>(graph: &G, root: G::Node) -> impl Iterator<Item = G::Node> {
    post_order(graph, root).rev()
}
