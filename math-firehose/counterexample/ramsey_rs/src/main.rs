// Cycle edge-tuple extractor for the Ramsey C_L CEGAR loop.
//
// Same enumeration semantics as ramsey_c9.collect_cycles: a simple cycle of
// exactly `length` vertices is generated from its minimum vertex only (every
// neighbour pushed is greater than the start), in both directions, and
// de-duplicated by its edge set.  The process protocol is line based so the
// Python side needs no JSON dependency:
//
// stdin:
//   <n> <length> <max_cycles> <node_budget>      (0 = unlimited)
//   n lines: space-separated neighbours of each vertex
// stdout:
//   CYCLE <u>-<v> <u>-<v> ...                    one line per cycle, sorted edges
//   END exhausted=<0|1> nodes=<N> cycles=<C>
//
// n is limited to 64 (bitmask adjacency).  `exhausted=1` means the node
// budget ran out: the cycles printed are a prefix, never a complete list.

use std::collections::HashSet;
use std::io::{self, Read, Write};

struct Scan {
    length: usize,
    adj: Vec<u64>,
    keep: u64,
    path: Vec<usize>,
    on_path: u64,
    nodes: u64,
    node_budget: u64,
    max_cycles: usize,
    seen: HashSet<Vec<(usize, usize)>>,
    cycles: Vec<Vec<(usize, usize)>>,
    exhausted: bool,
}

impl Scan {
    // Returns false when the search must stop (budget or max_cycles).
    fn dfs(&mut self, v: usize, start: usize) -> bool {
        self.nodes += 1;
        if self.node_budget != 0 && self.nodes > self.node_budget {
            self.exhausted = true;
            return false;
        }
        if self.path.len() == self.length {
            if self.adj[v] & (1u64 << start) != 0 {
                let mut edges: Vec<(usize, usize)> = self
                    .path
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| {
                        let b = self.path[(i + 1) % self.length];
                        (a.min(b), a.max(b))
                    })
                    .collect();
                edges.sort_unstable();
                if self.seen.insert(edges.clone()) {
                    self.cycles.push(edges);
                    if self.max_cycles != 0 && self.cycles.len() >= self.max_cycles {
                        return false;
                    }
                }
            }
            return true;
        }
        let mut neighbours = self.adj[v] & !self.on_path & self.keep;
        // Keep the start minimal: only vertices greater than the start.
        if start + 1 < 64 {
            neighbours &= !((1u64 << (start + 1)) - 1);
        } else {
            neighbours = 0;
        }
        while neighbours != 0 {
            let w = neighbours.trailing_zeros() as usize;
            neighbours &= neighbours - 1;
            self.path.push(w);
            self.on_path |= 1u64 << w;
            if !self.dfs(w, start) {
                return false;
            }
            self.on_path &= !(1u64 << w);
            self.path.pop();
        }
        true
    }
}

fn keep_mask(n: usize, adj: &[u64], length: usize) -> u64 {
    // Mirrors the structural prunes of ramsey_c9.collect_cycles: a length-cycle
    // needs a component with at least `length` vertices, and for odd lengths a
    // non-bipartite one.
    let mut keep = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
    let mut comp = vec![usize::MAX; n];
    for root in 0..n {
        if comp[root] != usize::MAX {
            continue;
        }
        let mut members = Vec::new();
        let mut stack = vec![root];
        comp[root] = root;
        while let Some(v) = stack.pop() {
            members.push(v);
            let mut nb = adj[v];
            while nb != 0 {
                let w = nb.trailing_zeros() as usize;
                nb &= nb - 1;
                if comp[w] == usize::MAX {
                    comp[w] = root;
                    stack.push(w);
                }
            }
        }
        let mut drop = members.len() < length;
        if !drop && length % 2 == 1 {
            let mut colour = vec![2u8; n];
            colour[members[0]] = 0;
            let mut stack = vec![members[0]];
            let mut bipartite = true;
            while let Some(v) = stack.pop() {
                let mut nb = adj[v];
                while nb != 0 {
                    let w = nb.trailing_zeros() as usize;
                    nb &= nb - 1;
                    if colour[w] == 2 {
                        colour[w] = 1 - colour[v];
                        stack.push(w);
                    } else if colour[w] == colour[v] {
                        bipartite = false;
                    }
                }
            }
            drop = bipartite;
        }
        if drop {
            for v in members {
                keep &= !(1u64 << v);
            }
        }
    }
    keep
}

fn main() {    let mut input = String::new();
    io::stdin().read_to_string(&mut input).expect("read stdin");
    let mut lines = input.lines();
    let header: Vec<u64> = lines
        .next()
        .expect("missing header")
        .split_whitespace()
        .map(|s| s.parse().expect("bad header number"))
        .collect();
    assert_eq!(header.len(), 4, "header: <n> <length> <max_cycles> <node_budget>");
    let n = header[0] as usize;
    let length = header[1] as usize;
    let max_cycles = header[2] as usize;
    let node_budget = header[3];
    assert!(n <= 64, "n must be <= 64 (bitmask adjacency)");

    let mut adj = vec![0u64; n];
    for (i, line) in lines.enumerate().take(n) {
        for token in line.split_whitespace() {
            let j: usize = token.parse().expect("bad neighbour");
            assert!(j < n && j != i, "bad neighbour {j} of {i}");
            adj[i] |= 1u64 << j;
        }
    }

    let start_time = std::time::Instant::now();
    let keep = keep_mask(n, &adj, length);
    let mut scan = Scan {
        length,
        adj,
        keep,
        path: Vec::with_capacity(length),
        on_path: 0,
        nodes: 0,
        node_budget,
        max_cycles,
        seen: HashSet::new(),
        cycles: Vec::new(),
        exhausted: false,
    };
    if length >= 3 && length <= n {
        for start in 0..n {
            if scan.keep & (1u64 << start) == 0 {
                continue;
            }
            scan.path.clear();
            scan.path.push(start);
            scan.on_path = 1u64 << start;
            if !scan.dfs(start, start) {
                break;
            }
            scan.on_path = 0;
        }
    }

    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for cycle in &scan.cycles {
        write!(out, "CYCLE").unwrap();
        for (a, b) in cycle {
            write!(out, " {a}-{b}").unwrap();
        }
        writeln!(out).unwrap();
    }
    writeln!(
        out,
        "END exhausted={} nodes={} cycles={} elapsed_ms={}",
        if scan.exhausted { 1 } else { 0 },
        scan.nodes,
        scan.cycles.len(),
        start_time.elapsed().as_millis()
    )
    .unwrap();
}
