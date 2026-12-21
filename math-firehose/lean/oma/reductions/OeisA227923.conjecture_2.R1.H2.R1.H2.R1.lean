import OMAReductions.R_OeisA227923_conjecture_2_R1_H2_R1
import Mathlib

/-
  Every n with 1154 < n ≤ 1304 satisfies the leftover claim of OeisA227923.conjecture_2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1004 < n ≤ 1154).
  The leftover is every n > 1304.
-/

namespace OMA.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1

private theorem exists_1155 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1155 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1156 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 1127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1157 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1158 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨215, 943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1159 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1160 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1161 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1162 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1163 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1164 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1165 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1166 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨39, 1127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1167 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1168 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1169 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1170 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨32, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1171 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨39, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1172 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1173 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1174 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1175 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1176 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨49, 1127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1177 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1178 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1179 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1180 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨22, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1181 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨49, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1182 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨22, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1183 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨205, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1184 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨39, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1185 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1186 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨399, 787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1187 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1188 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1189 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1190 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1191 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨74, 1117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1192 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1193 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1194 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨49, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1195 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1196 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨289, 907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1197 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1198 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1199 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨39, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1200 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1201 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨74, 1127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1202 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1203 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1204 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1205 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨47, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1206 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1207 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1208 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨70, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1209 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1210 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨22, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1211 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1212 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨74, 1138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1213 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨235, 978, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1214 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨82, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1215 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨70, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1216 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1217 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1218 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1219 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨74, 1145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1220 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1218, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1221 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1222 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1218, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1223 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1218, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1224 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1225 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1218, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1226 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1227 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1228 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1229 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1230 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1231 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1232 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1233 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1218, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1234 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1235 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨47, 1188, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1236 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1237 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1238 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨205, 1033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1239 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1240 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1241 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1242 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1243 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨85, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1244 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1245 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1246 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨114, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1247 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1248 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1249 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨47, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1250 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1251 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1252 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1253 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1254 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 1225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1255 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1256 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨124, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1257 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1258 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1259 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨99, 1160, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1260 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1258, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1261 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨39, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1262 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1263 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1258, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1264 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1265 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1266 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨599, 667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1267 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1268 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨110, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1269 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1270 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1271 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨49, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1272 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1273 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1258, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1274 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1275 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1276 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨74, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1277 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1258, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1278 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 1248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1279 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨14, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1280 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨15, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1281 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨459, 822, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1282 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨22, 1260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1283 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨40, 1243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1284 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨19, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1285 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨42, 1243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1286 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨159, 1127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1287 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨22, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1288 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 1258, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1289 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 1260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1290 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨30, 1260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1291 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨159, 1132, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1292 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨32, 1260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1293 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨135, 1158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1294 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨29, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1295 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨2, 1293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1296 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨74, 1222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1297 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨4, 1293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1298 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨5, 1293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1299 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨39, 1260, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1300 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨7, 1293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1301 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨99, 1202, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1302 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨9, 1293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1303 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨60, 1243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = 1304 ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime :=
  ⟨39, 1265, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1155_1174 (n : ℕ) (hlo : 1155 ≤ n) (hhi : n ≤ 1174) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
private theorem exists_block_1175_1194 (n : ℕ) (hlo : 1175 ≤ n) (hhi : n ≤ 1194) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
  · exact exists_1175
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
private theorem exists_block_1195_1214 (n : ℕ) (hlo : 1195 ≤ n) (hhi : n ≤ 1214) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
private theorem exists_block_1215_1234 (n : ℕ) (hlo : 1215 ≤ n) (hhi : n ≤ 1234) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
private theorem exists_block_1235_1254 (n : ℕ) (hlo : 1235 ≤ n) (hhi : n ≤ 1254) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
private theorem exists_block_1255_1274 (n : ℕ) (hlo : 1255 ≤ n) (hhi : n ≤ 1274) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
private theorem exists_block_1275_1294 (n : ℕ) (hlo : 1275 ≤ n) (hhi : n ≤ 1294) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
  · exact exists_1275
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
private theorem exists_block_1295_1304 (n : ℕ) (hlo : 1295 ≤ n) (hhi : n ≤ 1304) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  interval_cases n
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304

private theorem exists_of_range (n : ℕ) (hn : 1154 < n) (hN : n ≤ 1304) :
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime := by
  rcases Nat.lt_or_ge n 1175 with h1175 | h1175
  · exact exists_block_1155_1174 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1175)
  rcases Nat.lt_or_ge n 1195 with h1195 | h1195
  · exact exists_block_1175_1194 n h1175 (Nat.lt_succ_iff.mp h1195)
  rcases Nat.lt_or_ge n 1215 with h1215 | h1215
  · exact exists_block_1195_1214 n h1195 (Nat.lt_succ_iff.mp h1215)
  rcases Nat.lt_or_ge n 1235 with h1235 | h1235
  · exact exists_block_1215_1234 n h1215 (Nat.lt_succ_iff.mp h1235)
  rcases Nat.lt_or_ge n 1255 with h1255 | h1255
  · exact exists_block_1235_1254 n h1235 (Nat.lt_succ_iff.mp h1255)
  rcases Nat.lt_or_ge n 1275 with h1275 | h1275
  · exact exists_block_1255_1274 n h1255 (Nat.lt_succ_iff.mp h1275)
  rcases Nat.lt_or_ge n 1295 with h1295 | h1295
  · exact exists_block_1275_1294 n h1275 (Nat.lt_succ_iff.mp h1295)
  exact exists_block_1295_1304 n h1295 hN

def H1 : Prop :=
  ∀ n : ℕ, 1154 < n → n ≤ 1304 → ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1304 < n → n > 4 → n ≠ 13 → ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧ (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA227923_conjecture_2_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0 hx1
  rcases Nat.lt_or_ge 1304 n with h | h
  · exact h2 n h hx0 hx1
  · exact h1 n hl h

end OMA.R_OeisA227923_conjecture_2_R1_H2_R1_H2_R1
