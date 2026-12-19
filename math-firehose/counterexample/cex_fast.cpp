// Fast Erdos #64 property checker over graph6 streams.
//
// Reads graph6 graphs (nauty column-major bit order, n <= 64) from stdin and
// tests the Erdos #64 property: every graph with minimum degree >= 3 must
// contain a cycle whose length is a power of 2 (4, 8, 16, 32, 64).
// A graph with min degree >= 3 and no such cycle is a WITNESS.
//
// The adjacency is a uint64_t bitmask per vertex, so the whole check is
// word-parallel; the DFS enumerates simple paths from the smallest vertex of
// the putative cycle (each cycle is reached once per orientation, which only
// duplicates work, never the boolean answer).
//
// Usage:
//   geng -q -c -f -d3 12 | ./cex_fast --n 12 [--check] [--max-graphs M]
//
// --check prints "graph6 holds" per graph (cross-check against the Python
// predicate); otherwise a JSON summary (graphs, witnesses, elapsed, rate) is
// printed and the first witness per n is recorded in graph6 form.

#include <chrono>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

namespace {

int popcount64(uint64_t x) { return __builtin_popcountll(x); }

// Decode one graph6 line into adjacency masks. Returns false on bad input.
// nauty order: (0,1),(0,2),(1,2),(0,3),(1,3),(2,3),... (column-major).
bool decode_graph6(const std::string& line, int& n, uint64_t* adj) {
  if (line.empty()) return false;
  std::vector<int> values;
  values.reserve(line.size());
  for (char c : line) {
    int v = static_cast<unsigned char>(c) - 63;
    if (v < 0 || v > 63) return false;
    values.push_back(v);
  }
  n = values[0];
  // Single-byte header only: 63 ('~') starts nauty's multi-byte header.
  if (n <= 0 || n >= 63) return false;
  std::memset(adj, 0, sizeof(uint64_t) * 64);
  int bit = 0;
  for (int j = 1; j < n; ++j) {
    for (int i = 0; i < j; ++i, ++bit) {
      const int index = 1 + bit / 6;
      const int shift = 5 - (bit % 6);
      if (index >= static_cast<int>(values.size())) return false;
      if ((values[index] >> shift) & 1) {
        adj[i] |= (uint64_t{1} << j);
        adj[j] |= (uint64_t{1} << i);
      }
    }
  }
  return true;
}

// Depth-first simple-path search for a cycle of exactly `length` edges.
bool dfs_cycle(const uint64_t* adj, int start, int current, uint64_t visited,
               int depth, int length) {
  if (depth == length) return (adj[current] >> start) & 1;
  uint64_t candidates = adj[current] & ~visited;
  // Vertices below `start` are never used: each cycle is found once, from its
  // smallest vertex.
  candidates &= ~((uint64_t{1} << start) - 1);
  while (candidates) {
    const int next = __builtin_ctzll(candidates);
    candidates &= candidates - 1;
    if (dfs_cycle(adj, start, next, visited | (uint64_t{1} << next),
                  depth + 1, length)) {
      return true;
    }
  }
  return false;
}

bool has_power_of_two_cycle(const uint64_t* adj, int n) {
  for (int length = 4; length <= n; length <<= 1) {
    for (int start = 0; start < n; ++start) {
      if (dfs_cycle(adj, start, start, uint64_t{1} << start, 1, length)) {
        return true;
      }
    }
  }
  return false;
}

bool min_degree_at_least(const uint64_t* adj, int n, int degree) {
  for (int v = 0; v < n; ++v) {
    if (popcount64(adj[v]) < degree) return false;
  }
  return true;
}

}  // namespace

int main(int argc, char** argv) {
  int expected_n = 0;
  long long max_graphs = -1;
  bool check_mode = false;
  for (int i = 1; i < argc; ++i) {
    if (std::strcmp(argv[i], "--n") == 0 && i + 1 < argc) {
      expected_n = std::atoi(argv[++i]);
    } else if (std::strcmp(argv[i], "--max-graphs") == 0 && i + 1 < argc) {
      max_graphs = std::atoll(argv[++i]);
    } else if (std::strcmp(argv[i], "--check") == 0) {
      check_mode = true;
    } else {
      std::fprintf(stderr, "cex_fast: unknown argument %s\n", argv[i]);
      return 2;
    }
  }

  const auto start = std::chrono::steady_clock::now();
  long long graphs = 0;
  long long witnesses = 0;
  std::string first_witness;
  std::string line;
  uint64_t adj[64];
  while (std::getline(std::cin, line)) {
    if (!line.empty() && line.back() == '\r') line.pop_back();
    if (line.empty() || line[0] == '>') continue;
    if (max_graphs >= 0 && graphs >= max_graphs) break;
    int n = 0;
    if (!decode_graph6(line, n, adj)) continue;
    if (expected_n && n != expected_n) continue;
    ++graphs;
    const bool holds =
        !min_degree_at_least(adj, n, 3) || has_power_of_two_cycle(adj, n);
    if (!holds) {
      ++witnesses;
      if (first_witness.empty()) first_witness = line;
    }
    if (check_mode) {
      std::printf("%s %d\n", line.c_str(), holds ? 1 : 0);
    }
  }
  const auto end = std::chrono::steady_clock::now();
  const double elapsed =
      std::chrono::duration_cast<std::chrono::duration<double>>(end - start)
          .count();
  if (check_mode) return 0;
  std::string escaped;
  for (char c : first_witness) {
    if (c == '\\') escaped += "\\\\";
    else escaped += c;
  }
  std::printf(
      "{\"n\": %d, \"graphs\": %lld, \"witnesses\": %lld, "
      "\"elapsed_s\": %.3f, \"graphs_per_s\": %.1f, "
      "\"first_witness_graph6\": \"%s\"}\n",
      expected_n, graphs, witnesses, elapsed,
      elapsed > 0 ? static_cast<double>(graphs) / elapsed : 0.0,
      escaped.c_str());
  return 0;
}
