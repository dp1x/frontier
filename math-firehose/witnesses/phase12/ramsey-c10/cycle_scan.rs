// Cycle scanner for the Ramsey C_L search (Phase 12 speedup of
// ramsey_c9.collect_cycles).  Same DFS semantics: each simple cycle is
// generated from its minimum vertex, so every undirected cycle appears twice
// (once per direction) and the undirected count is directed/2.
//
// Usage:
//   cycle_scan n length seed percent node_budget
// The graph is K_n thinned by a deterministic LCG: edge (i,j) (i<j,
// lexicographic) is present when (state % 100) < percent.

struct Scan<'a> {
    n: usize,
    length: usize,
    adj: &'a [u64],
    path: Vec<usize>,
    on_path: u64,
    nodes: u64,
    directed: u64,
    node_budget: u64,
}

impl<'a> Scan<'a> {
    fn dfs(&mut self, v: usize, start: usize) -> bool {
        self.nodes += 1;
        if self.node_budget != 0 && self.nodes > self.node_budget {
            return false;
        }
        if self.path.len() == self.length {
            if self.adj[v] & (1 << start) != 0 {
                self.directed += 1;
            }
            return true;
        }
        let mut neighbours = self.adj[v] & !self.on_path;
        // only vertices greater than the start keep the start minimal
        if start + 1 < 64 {
            neighbours &= !((1u64 << (start + 1)) - 1);
        } else {
            neighbours = 0;
        }
        while neighbours != 0 {
            let w = neighbours.trailing_zeros() as usize;
            neighbours &= neighbours - 1;
            self.path.push(w);
            self.on_path |= 1 << w;
            if !self.dfs(w, start) {
                return false;
            }
            self.on_path &= !(1 << w);
            self.path.pop();
        }
        true
    }
}

fn main() {
    let args: Vec<u64> = std::env::args().skip(1)
        .filter_map(|s| s.parse().ok()).collect();
    let n = *args.first().unwrap_or(&20) as usize;
    let length = *args.get(1).unwrap_or(&10) as usize;
    let seed = *args.get(2).unwrap_or(&1);
    let percent = *args.get(3).unwrap_or(&50);
    let node_budget = *args.get(4).unwrap_or(&0);

    let mut state = seed | 1;
    let mut next = move || {
        state = state.wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        state
    };
    let mut adj = vec![0u64; n];
    for i in 0..n {
        for j in (i + 1)..n {
            if next() % 100 < percent {
                adj[i] |= 1 << j;
                adj[j] |= 1 << i;
            }
        }
    }

    let start_time = std::time::Instant::now();
    let mut scan = Scan {
        n, length, adj: &adj, path: Vec::with_capacity(length),
        on_path: 0, nodes: 0, directed: 0, node_budget,
    };
    let mut completed = true;
    for start in 0..n {
        scan.path.clear();
        scan.path.push(start);
        scan.on_path = 1 << start;
        if !scan.dfs(start, start) {
            completed = false;
            break;
        }
        scan.on_path = 0;
    }
    let elapsed = start_time.elapsed();
    println!("n={} length={} seed={} percent={}", n, length, seed, percent);
    println!("nodes={} directed={} cycles={} elapsed={:?} completed={}",
             scan.nodes, scan.directed, scan.directed / 2, elapsed, completed);
    println!("nodes_per_second={:.0}", scan.nodes as f64 / elapsed.as_secs_f64());
}
