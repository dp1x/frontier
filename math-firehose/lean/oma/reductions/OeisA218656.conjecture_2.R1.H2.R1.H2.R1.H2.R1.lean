import OMAReductions.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 2150 < n ≤ 2300 satisfies the leftover claim of OeisA218656.conjecture_2.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (2000 < n ≤ 2150).
  The leftover is every n > 2300.
-/

namespace OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2151 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2151 ∧ Nat.Prime (x ^ 2 + (2 * 2151 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2152 ∧ Nat.Prime (x ^ 2 + (2 * 2152 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2153 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2153 ∧ Nat.Prime (x ^ 2 + (2 * 2153 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2154 ∧ Nat.Prime (x ^ 2 + (2 * 2154 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2155 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2155 ∧ Nat.Prime (x ^ 2 + (2 * 2155 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2156 ∧ Nat.Prime (x ^ 2 + (2 * 2156 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2157 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2157 ∧ Nat.Prime (x ^ 2 + (2 * 2157 + 1 - x) ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2158 ∧ Nat.Prime (x ^ 2 + (2 * 2158 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2159 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2159 ∧ Nat.Prime (x ^ 2 + (2 * 2159 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2160 ∧ Nat.Prime (x ^ 2 + (2 * 2160 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2161 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2161 ∧ Nat.Prime (x ^ 2 + (2 * 2161 + 1 - x) ^ 2) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2162 ∧ Nat.Prime (x ^ 2 + (2 * 2162 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2163 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2163 ∧ Nat.Prime (x ^ 2 + (2 * 2163 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2164 ∧ Nat.Prime (x ^ 2 + (2 * 2164 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2165 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2165 ∧ Nat.Prime (x ^ 2 + (2 * 2165 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2166 ∧ Nat.Prime (x ^ 2 + (2 * 2166 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2167 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2167 ∧ Nat.Prime (x ^ 2 + (2 * 2167 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2168 ∧ Nat.Prime (x ^ 2 + (2 * 2168 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2169 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2169 ∧ Nat.Prime (x ^ 2 + (2 * 2169 + 1 - x) ^ 2) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2170 ∧ Nat.Prime (x ^ 2 + (2 * 2170 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2171 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2171 ∧ Nat.Prime (x ^ 2 + (2 * 2171 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2172 ∧ Nat.Prime (x ^ 2 + (2 * 2172 + 1 - x) ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2173 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2173 ∧ Nat.Prime (x ^ 2 + (2 * 2173 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2174 ∧ Nat.Prime (x ^ 2 + (2 * 2174 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2175 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2175 ∧ Nat.Prime (x ^ 2 + (2 * 2175 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2176 ∧ Nat.Prime (x ^ 2 + (2 * 2176 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2177 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2177 ∧ Nat.Prime (x ^ 2 + (2 * 2177 + 1 - x) ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2178 ∧ Nat.Prime (x ^ 2 + (2 * 2178 + 1 - x) ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2179 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2179 ∧ Nat.Prime (x ^ 2 + (2 * 2179 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2180 ∧ Nat.Prime (x ^ 2 + (2 * 2180 + 1 - x) ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2181 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2181 ∧ Nat.Prime (x ^ 2 + (2 * 2181 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2182 ∧ Nat.Prime (x ^ 2 + (2 * 2182 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2183 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2183 ∧ Nat.Prime (x ^ 2 + (2 * 2183 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2184 ∧ Nat.Prime (x ^ 2 + (2 * 2184 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2185 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2185 ∧ Nat.Prime (x ^ 2 + (2 * 2185 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2186 ∧ Nat.Prime (x ^ 2 + (2 * 2186 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2187 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2187 ∧ Nat.Prime (x ^ 2 + (2 * 2187 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2188 ∧ Nat.Prime (x ^ 2 + (2 * 2188 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2189 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2189 ∧ Nat.Prime (x ^ 2 + (2 * 2189 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2190 ∧ Nat.Prime (x ^ 2 + (2 * 2190 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2191 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2191 ∧ Nat.Prime (x ^ 2 + (2 * 2191 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2192 ∧ Nat.Prime (x ^ 2 + (2 * 2192 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2193 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2193 ∧ Nat.Prime (x ^ 2 + (2 * 2193 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2194 ∧ Nat.Prime (x ^ 2 + (2 * 2194 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2195 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2195 ∧ Nat.Prime (x ^ 2 + (2 * 2195 + 1 - x) ^ 2) :=
  ⟨26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2196 ∧ Nat.Prime (x ^ 2 + (2 * 2196 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2197 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2197 ∧ Nat.Prime (x ^ 2 + (2 * 2197 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2198 ∧ Nat.Prime (x ^ 2 + (2 * 2198 + 1 - x) ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2199 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2199 ∧ Nat.Prime (x ^ 2 + (2 * 2199 + 1 - x) ^ 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2200 ∧ Nat.Prime (x ^ 2 + (2 * 2200 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2201 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2201 ∧ Nat.Prime (x ^ 2 + (2 * 2201 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2202 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2202 ∧ Nat.Prime (x ^ 2 + (2 * 2202 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2203 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2203 ∧ Nat.Prime (x ^ 2 + (2 * 2203 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2204 ∧ Nat.Prime (x ^ 2 + (2 * 2204 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2205 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2205 ∧ Nat.Prime (x ^ 2 + (2 * 2205 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2206 ∧ Nat.Prime (x ^ 2 + (2 * 2206 + 1 - x) ^ 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2207 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2207 ∧ Nat.Prime (x ^ 2 + (2 * 2207 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2208 ∧ Nat.Prime (x ^ 2 + (2 * 2208 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2209 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2209 ∧ Nat.Prime (x ^ 2 + (2 * 2209 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2210 ∧ Nat.Prime (x ^ 2 + (2 * 2210 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2211 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2211 ∧ Nat.Prime (x ^ 2 + (2 * 2211 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2212 ∧ Nat.Prime (x ^ 2 + (2 * 2212 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2213 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2213 ∧ Nat.Prime (x ^ 2 + (2 * 2213 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2214 ∧ Nat.Prime (x ^ 2 + (2 * 2214 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2215 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2215 ∧ Nat.Prime (x ^ 2 + (2 * 2215 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2216 ∧ Nat.Prime (x ^ 2 + (2 * 2216 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2217 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2217 ∧ Nat.Prime (x ^ 2 + (2 * 2217 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2218 ∧ Nat.Prime (x ^ 2 + (2 * 2218 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2219 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2219 ∧ Nat.Prime (x ^ 2 + (2 * 2219 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2220 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2220 ∧ Nat.Prime (x ^ 2 + (2 * 2220 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2221 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2221 ∧ Nat.Prime (x ^ 2 + (2 * 2221 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2222 ∧ Nat.Prime (x ^ 2 + (2 * 2222 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2223 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2223 ∧ Nat.Prime (x ^ 2 + (2 * 2223 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2224 ∧ Nat.Prime (x ^ 2 + (2 * 2224 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2225 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2225 ∧ Nat.Prime (x ^ 2 + (2 * 2225 + 1 - x) ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2226 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2226 ∧ Nat.Prime (x ^ 2 + (2 * 2226 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2227 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2227 ∧ Nat.Prime (x ^ 2 + (2 * 2227 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2228 ∧ Nat.Prime (x ^ 2 + (2 * 2228 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2229 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2229 ∧ Nat.Prime (x ^ 2 + (2 * 2229 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2230 ∧ Nat.Prime (x ^ 2 + (2 * 2230 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2231 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2231 ∧ Nat.Prime (x ^ 2 + (2 * 2231 + 1 - x) ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2232 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2232 ∧ Nat.Prime (x ^ 2 + (2 * 2232 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2233 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2233 ∧ Nat.Prime (x ^ 2 + (2 * 2233 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2234 ∧ Nat.Prime (x ^ 2 + (2 * 2234 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2235 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2235 ∧ Nat.Prime (x ^ 2 + (2 * 2235 + 1 - x) ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2236 ∧ Nat.Prime (x ^ 2 + (2 * 2236 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2237 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2237 ∧ Nat.Prime (x ^ 2 + (2 * 2237 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2238 ∧ Nat.Prime (x ^ 2 + (2 * 2238 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2239 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2239 ∧ Nat.Prime (x ^ 2 + (2 * 2239 + 1 - x) ^ 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2240 ∧ Nat.Prime (x ^ 2 + (2 * 2240 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2241 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2241 ∧ Nat.Prime (x ^ 2 + (2 * 2241 + 1 - x) ^ 2) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2242 ∧ Nat.Prime (x ^ 2 + (2 * 2242 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2243 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2243 ∧ Nat.Prime (x ^ 2 + (2 * 2243 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2244 ∧ Nat.Prime (x ^ 2 + (2 * 2244 + 1 - x) ^ 2) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2245 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2245 ∧ Nat.Prime (x ^ 2 + (2 * 2245 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2246 ∧ Nat.Prime (x ^ 2 + (2 * 2246 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2247 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2247 ∧ Nat.Prime (x ^ 2 + (2 * 2247 + 1 - x) ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2248 ∧ Nat.Prime (x ^ 2 + (2 * 2248 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2249 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2249 ∧ Nat.Prime (x ^ 2 + (2 * 2249 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2250 ∧ Nat.Prime (x ^ 2 + (2 * 2250 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2251 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2251 ∧ Nat.Prime (x ^ 2 + (2 * 2251 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2252 ∧ Nat.Prime (x ^ 2 + (2 * 2252 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2253 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2253 ∧ Nat.Prime (x ^ 2 + (2 * 2253 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2254 ∧ Nat.Prime (x ^ 2 + (2 * 2254 + 1 - x) ^ 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2255 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2255 ∧ Nat.Prime (x ^ 2 + (2 * 2255 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2256 ∧ Nat.Prime (x ^ 2 + (2 * 2256 + 1 - x) ^ 2) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2257 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2257 ∧ Nat.Prime (x ^ 2 + (2 * 2257 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2258 ∧ Nat.Prime (x ^ 2 + (2 * 2258 + 1 - x) ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2259 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2259 ∧ Nat.Prime (x ^ 2 + (2 * 2259 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2260 ∧ Nat.Prime (x ^ 2 + (2 * 2260 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2261 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2261 ∧ Nat.Prime (x ^ 2 + (2 * 2261 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2262 ∧ Nat.Prime (x ^ 2 + (2 * 2262 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2263 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2263 ∧ Nat.Prime (x ^ 2 + (2 * 2263 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2264 ∧ Nat.Prime (x ^ 2 + (2 * 2264 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2265 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2265 ∧ Nat.Prime (x ^ 2 + (2 * 2265 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2266 ∧ Nat.Prime (x ^ 2 + (2 * 2266 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2267 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2267 ∧ Nat.Prime (x ^ 2 + (2 * 2267 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2268 ∧ Nat.Prime (x ^ 2 + (2 * 2268 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2269 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2269 ∧ Nat.Prime (x ^ 2 + (2 * 2269 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2270 ∧ Nat.Prime (x ^ 2 + (2 * 2270 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2271 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2271 ∧ Nat.Prime (x ^ 2 + (2 * 2271 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2272 ∧ Nat.Prime (x ^ 2 + (2 * 2272 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2273 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2273 ∧ Nat.Prime (x ^ 2 + (2 * 2273 + 1 - x) ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2274 ∧ Nat.Prime (x ^ 2 + (2 * 2274 + 1 - x) ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2275 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2275 ∧ Nat.Prime (x ^ 2 + (2 * 2275 + 1 - x) ^ 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2276 ∧ Nat.Prime (x ^ 2 + (2 * 2276 + 1 - x) ^ 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2277 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2277 ∧ Nat.Prime (x ^ 2 + (2 * 2277 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2278 ∧ Nat.Prime (x ^ 2 + (2 * 2278 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2279 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2279 ∧ Nat.Prime (x ^ 2 + (2 * 2279 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2280 ∧ Nat.Prime (x ^ 2 + (2 * 2280 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2281 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2281 ∧ Nat.Prime (x ^ 2 + (2 * 2281 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2282 ∧ Nat.Prime (x ^ 2 + (2 * 2282 + 1 - x) ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2283 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2283 ∧ Nat.Prime (x ^ 2 + (2 * 2283 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2284 ∧ Nat.Prime (x ^ 2 + (2 * 2284 + 1 - x) ^ 2) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2285 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2285 ∧ Nat.Prime (x ^ 2 + (2 * 2285 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2286 ∧ Nat.Prime (x ^ 2 + (2 * 2286 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2287 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2287 ∧ Nat.Prime (x ^ 2 + (2 * 2287 + 1 - x) ^ 2) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2288 ∧ Nat.Prime (x ^ 2 + (2 * 2288 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2289 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2289 ∧ Nat.Prime (x ^ 2 + (2 * 2289 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2290 ∧ Nat.Prime (x ^ 2 + (2 * 2290 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2291 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2291 ∧ Nat.Prime (x ^ 2 + (2 * 2291 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2292 ∧ Nat.Prime (x ^ 2 + (2 * 2292 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2293 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2293 ∧ Nat.Prime (x ^ 2 + (2 * 2293 + 1 - x) ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2294 ∧ Nat.Prime (x ^ 2 + (2 * 2294 + 1 - x) ^ 2) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2295 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2295 ∧ Nat.Prime (x ^ 2 + (2 * 2295 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2296 ∧ Nat.Prime (x ^ 2 + (2 * 2296 + 1 - x) ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2297 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2297 ∧ Nat.Prime (x ^ 2 + (2 * 2297 + 1 - x) ^ 2) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2298 ∧ Nat.Prime (x ^ 2 + (2 * 2298 + 1 - x) ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2299 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2299 ∧ Nat.Prime (x ^ 2 + (2 * 2299 + 1 - x) ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 2300 ∧ Nat.Prime (x ^ 2 + (2 * 2300 + 1 - x) ^ 2) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2151_2170 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2170) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2151
  · exact exists_2152
  · exact exists_2153
  · exact exists_2154
  · exact exists_2155
  · exact exists_2156
  · exact exists_2157
  · exact exists_2158
  · exact exists_2159
  · exact exists_2160
  · exact exists_2161
  · exact exists_2162
  · exact exists_2163
  · exact exists_2164
  · exact exists_2165
  · exact exists_2166
  · exact exists_2167
  · exact exists_2168
  · exact exists_2169
  · exact exists_2170
private theorem exists_block_2171_2190 (n : ℕ) (hlo : 2171 ≤ n) (hhi : n ≤ 2190) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2171
  · exact exists_2172
  · exact exists_2173
  · exact exists_2174
  · exact exists_2175
  · exact exists_2176
  · exact exists_2177
  · exact exists_2178
  · exact exists_2179
  · exact exists_2180
  · exact exists_2181
  · exact exists_2182
  · exact exists_2183
  · exact exists_2184
  · exact exists_2185
  · exact exists_2186
  · exact exists_2187
  · exact exists_2188
  · exact exists_2189
  · exact exists_2190
private theorem exists_block_2191_2210 (n : ℕ) (hlo : 2191 ≤ n) (hhi : n ≤ 2210) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2191
  · exact exists_2192
  · exact exists_2193
  · exact exists_2194
  · exact exists_2195
  · exact exists_2196
  · exact exists_2197
  · exact exists_2198
  · exact exists_2199
  · exact exists_2200
  · exact exists_2201
  · exact exists_2202
  · exact exists_2203
  · exact exists_2204
  · exact exists_2205
  · exact exists_2206
  · exact exists_2207
  · exact exists_2208
  · exact exists_2209
  · exact exists_2210
private theorem exists_block_2211_2230 (n : ℕ) (hlo : 2211 ≤ n) (hhi : n ≤ 2230) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2211
  · exact exists_2212
  · exact exists_2213
  · exact exists_2214
  · exact exists_2215
  · exact exists_2216
  · exact exists_2217
  · exact exists_2218
  · exact exists_2219
  · exact exists_2220
  · exact exists_2221
  · exact exists_2222
  · exact exists_2223
  · exact exists_2224
  · exact exists_2225
  · exact exists_2226
  · exact exists_2227
  · exact exists_2228
  · exact exists_2229
  · exact exists_2230
private theorem exists_block_2231_2250 (n : ℕ) (hlo : 2231 ≤ n) (hhi : n ≤ 2250) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2231
  · exact exists_2232
  · exact exists_2233
  · exact exists_2234
  · exact exists_2235
  · exact exists_2236
  · exact exists_2237
  · exact exists_2238
  · exact exists_2239
  · exact exists_2240
  · exact exists_2241
  · exact exists_2242
  · exact exists_2243
  · exact exists_2244
  · exact exists_2245
  · exact exists_2246
  · exact exists_2247
  · exact exists_2248
  · exact exists_2249
  · exact exists_2250
private theorem exists_block_2251_2270 (n : ℕ) (hlo : 2251 ≤ n) (hhi : n ≤ 2270) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2251
  · exact exists_2252
  · exact exists_2253
  · exact exists_2254
  · exact exists_2255
  · exact exists_2256
  · exact exists_2257
  · exact exists_2258
  · exact exists_2259
  · exact exists_2260
  · exact exists_2261
  · exact exists_2262
  · exact exists_2263
  · exact exists_2264
  · exact exists_2265
  · exact exists_2266
  · exact exists_2267
  · exact exists_2268
  · exact exists_2269
  · exact exists_2270
private theorem exists_block_2271_2290 (n : ℕ) (hlo : 2271 ≤ n) (hhi : n ≤ 2290) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2271
  · exact exists_2272
  · exact exists_2273
  · exact exists_2274
  · exact exists_2275
  · exact exists_2276
  · exact exists_2277
  · exact exists_2278
  · exact exists_2279
  · exact exists_2280
  · exact exists_2281
  · exact exists_2282
  · exact exists_2283
  · exact exists_2284
  · exact exists_2285
  · exact exists_2286
  · exact exists_2287
  · exact exists_2288
  · exact exists_2289
  · exact exists_2290
private theorem exists_block_2291_2300 (n : ℕ) (hlo : 2291 ≤ n) (hhi : n ≤ 2300) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  interval_cases n
  · exact exists_2291
  · exact exists_2292
  · exact exists_2293
  · exact exists_2294
  · exact exists_2295
  · exact exists_2296
  · exact exists_2297
  · exact exists_2298
  · exact exists_2299
  · exact exists_2300

private theorem exists_of_range (n : ℕ) (hn : 2150 < n) (hN : n ≤ 2300) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  rcases Nat.lt_or_ge n 2171 with h2171 | h2171
  · exact exists_block_2151_2170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2171)
  rcases Nat.lt_or_ge n 2191 with h2191 | h2191
  · exact exists_block_2171_2190 n h2171 (Nat.lt_succ_iff.mp h2191)
  rcases Nat.lt_or_ge n 2211 with h2211 | h2211
  · exact exists_block_2191_2210 n h2191 (Nat.lt_succ_iff.mp h2211)
  rcases Nat.lt_or_ge n 2231 with h2231 | h2231
  · exact exists_block_2211_2230 n h2211 (Nat.lt_succ_iff.mp h2231)
  rcases Nat.lt_or_ge n 2251 with h2251 | h2251
  · exact exists_block_2231_2250 n h2231 (Nat.lt_succ_iff.mp h2251)
  rcases Nat.lt_or_ge n 2271 with h2271 | h2271
  · exact exists_block_2251_2270 n h2251 (Nat.lt_succ_iff.mp h2271)
  rcases Nat.lt_or_ge n 2291 with h2291 | h2291
  · exact exists_block_2271_2290 n h2271 (Nat.lt_succ_iff.mp h2291)
  exact exists_block_2291_2300 n h2291 hN

def H1 : Prop :=
  ∀ n : ℕ, 2150 < n → n ≤ 2300 → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 2300 < n → 1000 < n → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0
  rcases Nat.lt_or_ge 2300 n with h | h
  · exact h2 n h hx0
  · exact h1 n hl h

end OMA.R_OeisA218656_conjecture_2_R1_H2_R1_H2_R1_H2_R1
