import OMAReductions.R_mse_5099977_R1_H2_R1
import Mathlib

/-
  Every n with 1150 < n ≤ 1300 satisfies the leftover claim of mse-5099977.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1000 < n ≤ 1150).
  The leftover is every n > 1300.
-/

namespace OMA.R_mse_5099977_R1_H2_R1_H2_R1

private theorem exists_1151 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1151 ∧ (1151 + k).Prime ∧ (1151 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1152 ∧ (1152 + k).Prime ∧ (1152 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1153 ∧ (1153 + k).Prime ∧ (1153 * k + 1).Prime :=
  ⟨76, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1154 ∧ (1154 + k).Prime ∧ (1154 * k + 1).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1155 ∧ (1155 + k).Prime ∧ (1155 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1156 ∧ (1156 + k).Prime ∧ (1156 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1157 ∧ (1157 + k).Prime ∧ (1157 * k + 1).Prime :=
  ⟨44, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1158 ∧ (1158 + k).Prime ∧ (1158 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1159 ∧ (1159 + k).Prime ∧ (1159 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1160 ∧ (1160 + k).Prime ∧ (1160 * k + 1).Prime :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1161 ∧ (1161 + k).Prime ∧ (1161 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1162 ∧ (1162 + k).Prime ∧ (1162 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1163 ∧ (1163 + k).Prime ∧ (1163 * k + 1).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1164 ∧ (1164 + k).Prime ∧ (1164 * k + 1).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1165 ∧ (1165 + k).Prime ∧ (1165 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1166 ∧ (1166 + k).Prime ∧ (1166 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1167 ∧ (1167 + k).Prime ∧ (1167 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1168 ∧ (1168 + k).Prime ∧ (1168 * k + 1).Prime :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1169 ∧ (1169 + k).Prime ∧ (1169 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1170 ∧ (1170 + k).Prime ∧ (1170 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1171 ∧ (1171 + k).Prime ∧ (1171 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1172 ∧ (1172 + k).Prime ∧ (1172 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1173 ∧ (1173 + k).Prime ∧ (1173 * k + 1).Prime :=
  ⟨44, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1174 ∧ (1174 + k).Prime ∧ (1174 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1175 ∧ (1175 + k).Prime ∧ (1175 * k + 1).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1176 ∧ (1176 + k).Prime ∧ (1176 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1177 ∧ (1177 + k).Prime ∧ (1177 * k + 1).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1178 ∧ (1178 + k).Prime ∧ (1178 * k + 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1179 ∧ (1179 + k).Prime ∧ (1179 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1180 ∧ (1180 + k).Prime ∧ (1180 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1181 ∧ (1181 + k).Prime ∧ (1181 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1182 ∧ (1182 + k).Prime ∧ (1182 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1183 ∧ (1183 + k).Prime ∧ (1183 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1184 ∧ (1184 + k).Prime ∧ (1184 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1185 ∧ (1185 + k).Prime ∧ (1185 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1186 ∧ (1186 + k).Prime ∧ (1186 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1187 ∧ (1187 + k).Prime ∧ (1187 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1188 ∧ (1188 + k).Prime ∧ (1188 * k + 1).Prime :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1189 ∧ (1189 + k).Prime ∧ (1189 * k + 1).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1190 ∧ (1190 + k).Prime ∧ (1190 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1191 ∧ (1191 + k).Prime ∧ (1191 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1192 ∧ (1192 + k).Prime ∧ (1192 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1193 ∧ (1193 + k).Prime ∧ (1193 * k + 1).Prime :=
  ⟨56, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1194 ∧ (1194 + k).Prime ∧ (1194 * k + 1).Prime :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1195 ∧ (1195 + k).Prime ∧ (1195 * k + 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1196 ∧ (1196 + k).Prime ∧ (1196 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1197 ∧ (1197 + k).Prime ∧ (1197 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1198 ∧ (1198 + k).Prime ∧ (1198 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1199 ∧ (1199 + k).Prime ∧ (1199 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1200 ∧ (1200 + k).Prime ∧ (1200 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1201 ∧ (1201 + k).Prime ∧ (1201 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1202 ∧ (1202 + k).Prime ∧ (1202 * k + 1).Prime :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1203 ∧ (1203 + k).Prime ∧ (1203 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1204 ∧ (1204 + k).Prime ∧ (1204 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1205 ∧ (1205 + k).Prime ∧ (1205 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1206 ∧ (1206 + k).Prime ∧ (1206 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1207 ∧ (1207 + k).Prime ∧ (1207 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1208 ∧ (1208 + k).Prime ∧ (1208 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1209 ∧ (1209 + k).Prime ∧ (1209 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1210 ∧ (1210 + k).Prime ∧ (1210 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1211 ∧ (1211 + k).Prime ∧ (1211 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1212 ∧ (1212 + k).Prime ∧ (1212 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1213 ∧ (1213 + k).Prime ∧ (1213 * k + 1).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1214 ∧ (1214 + k).Prime ∧ (1214 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1215 ∧ (1215 + k).Prime ∧ (1215 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1216 ∧ (1216 + k).Prime ∧ (1216 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1217 ∧ (1217 + k).Prime ∧ (1217 * k + 1).Prime :=
  ⟨74, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1218 ∧ (1218 + k).Prime ∧ (1218 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1219 ∧ (1219 + k).Prime ∧ (1219 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1220 ∧ (1220 + k).Prime ∧ (1220 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1221 ∧ (1221 + k).Prime ∧ (1221 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1222 ∧ (1222 + k).Prime ∧ (1222 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1223 ∧ (1223 + k).Prime ∧ (1223 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1224 ∧ (1224 + k).Prime ∧ (1224 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1225 ∧ (1225 + k).Prime ∧ (1225 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1226 ∧ (1226 + k).Prime ∧ (1226 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1227 ∧ (1227 + k).Prime ∧ (1227 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1228 ∧ (1228 + k).Prime ∧ (1228 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1229 ∧ (1229 + k).Prime ∧ (1229 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1230 ∧ (1230 + k).Prime ∧ (1230 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1231 ∧ (1231 + k).Prime ∧ (1231 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1232 ∧ (1232 + k).Prime ∧ (1232 * k + 1).Prime :=
  ⟨45, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1233 ∧ (1233 + k).Prime ∧ (1233 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1234 ∧ (1234 + k).Prime ∧ (1234 * k + 1).Prime :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1235 ∧ (1235 + k).Prime ∧ (1235 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1236 ∧ (1236 + k).Prime ∧ (1236 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1237 ∧ (1237 + k).Prime ∧ (1237 * k + 1).Prime :=
  ⟨40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1238 ∧ (1238 + k).Prime ∧ (1238 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1239 ∧ (1239 + k).Prime ∧ (1239 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1240 ∧ (1240 + k).Prime ∧ (1240 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1241 ∧ (1241 + k).Prime ∧ (1241 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1242 ∧ (1242 + k).Prime ∧ (1242 * k + 1).Prime :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1243 ∧ (1243 + k).Prime ∧ (1243 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1244 ∧ (1244 + k).Prime ∧ (1244 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1245 ∧ (1245 + k).Prime ∧ (1245 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1246 ∧ (1246 + k).Prime ∧ (1246 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1247 ∧ (1247 + k).Prime ∧ (1247 * k + 1).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1248 ∧ (1248 + k).Prime ∧ (1248 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1249 ∧ (1249 + k).Prime ∧ (1249 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1250 ∧ (1250 + k).Prime ∧ (1250 * k + 1).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1251 ∧ (1251 + k).Prime ∧ (1251 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1252 ∧ (1252 + k).Prime ∧ (1252 * k + 1).Prime :=
  ⟨51, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1253 ∧ (1253 + k).Prime ∧ (1253 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1254 ∧ (1254 + k).Prime ∧ (1254 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1255 ∧ (1255 + k).Prime ∧ (1255 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1256 ∧ (1256 + k).Prime ∧ (1256 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1257 ∧ (1257 + k).Prime ∧ (1257 * k + 1).Prime :=
  ⟨50, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1258 ∧ (1258 + k).Prime ∧ (1258 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1259 ∧ (1259 + k).Prime ∧ (1259 * k + 1).Prime :=
  ⟨32, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1260 ∧ (1260 + k).Prime ∧ (1260 * k + 1).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1261 ∧ (1261 + k).Prime ∧ (1261 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1262 ∧ (1262 + k).Prime ∧ (1262 * k + 1).Prime :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1263 ∧ (1263 + k).Prime ∧ (1263 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1264 ∧ (1264 + k).Prime ∧ (1264 * k + 1).Prime :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1265 ∧ (1265 + k).Prime ∧ (1265 * k + 1).Prime :=
  ⟨36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1266 ∧ (1266 + k).Prime ∧ (1266 * k + 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1267 ∧ (1267 + k).Prime ∧ (1267 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1268 ∧ (1268 + k).Prime ∧ (1268 * k + 1).Prime :=
  ⟨35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1269 ∧ (1269 + k).Prime ∧ (1269 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1270 ∧ (1270 + k).Prime ∧ (1270 * k + 1).Prime :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1271 ∧ (1271 + k).Prime ∧ (1271 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1272 ∧ (1272 + k).Prime ∧ (1272 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1273 ∧ (1273 + k).Prime ∧ (1273 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1274 ∧ (1274 + k).Prime ∧ (1274 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1275 ∧ (1275 + k).Prime ∧ (1275 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1276 ∧ (1276 + k).Prime ∧ (1276 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1277 ∧ (1277 + k).Prime ∧ (1277 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1278 ∧ (1278 + k).Prime ∧ (1278 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1279 ∧ (1279 + k).Prime ∧ (1279 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1280 ∧ (1280 + k).Prime ∧ (1280 * k + 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1281 ∧ (1281 + k).Prime ∧ (1281 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1282 ∧ (1282 + k).Prime ∧ (1282 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1283 ∧ (1283 + k).Prime ∧ (1283 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1284 ∧ (1284 + k).Prime ∧ (1284 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1285 ∧ (1285 + k).Prime ∧ (1285 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1286 ∧ (1286 + k).Prime ∧ (1286 * k + 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1287 ∧ (1287 + k).Prime ∧ (1287 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1288 ∧ (1288 + k).Prime ∧ (1288 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1289 ∧ (1289 + k).Prime ∧ (1289 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1290 ∧ (1290 + k).Prime ∧ (1290 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1291 ∧ (1291 + k).Prime ∧ (1291 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1292 ∧ (1292 + k).Prime ∧ (1292 * k + 1).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1293 ∧ (1293 + k).Prime ∧ (1293 * k + 1).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1294 ∧ (1294 + k).Prime ∧ (1294 * k + 1).Prime :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1295 ∧ (1295 + k).Prime ∧ (1295 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1296 ∧ (1296 + k).Prime ∧ (1296 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1297 ∧ (1297 + k).Prime ∧ (1297 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1298 ∧ (1298 + k).Prime ∧ (1298 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1299 ∧ (1299 + k).Prime ∧ (1299 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1300 ∧ (1300 + k).Prime ∧ (1300 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1151_1170 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1170) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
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
private theorem exists_block_1171_1190 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1190) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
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
private theorem exists_block_1191_1210 (n : ℕ) (hlo : 1191 ≤ n) (hhi : n ≤ 1210) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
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
private theorem exists_block_1211_1230 (n : ℕ) (hlo : 1211 ≤ n) (hhi : n ≤ 1230) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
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
private theorem exists_block_1231_1250 (n : ℕ) (hlo : 1231 ≤ n) (hhi : n ≤ 1250) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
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
private theorem exists_block_1251_1270 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1270) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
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
private theorem exists_block_1271_1290 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1290) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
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
private theorem exists_block_1291_1300 (n : ℕ) (hlo : 1291 ≤ n) (hhi : n ≤ 1300) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  interval_cases n
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300

private theorem exists_of_range (n : ℕ) (hn : 1150 < n) (hN : n ≤ 1300) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  rcases Nat.lt_or_ge n 1171 with h1171 | h1171
  · exact exists_block_1151_1170 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1171)
  rcases Nat.lt_or_ge n 1191 with h1191 | h1191
  · exact exists_block_1171_1190 n h1171 (Nat.lt_succ_iff.mp h1191)
  rcases Nat.lt_or_ge n 1211 with h1211 | h1211
  · exact exists_block_1191_1210 n h1191 (Nat.lt_succ_iff.mp h1211)
  rcases Nat.lt_or_ge n 1231 with h1231 | h1231
  · exact exists_block_1211_1230 n h1211 (Nat.lt_succ_iff.mp h1231)
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact exists_block_1231_1250 n h1231 (Nat.lt_succ_iff.mp h1251)
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact exists_block_1251_1270 n h1251 (Nat.lt_succ_iff.mp h1271)
  rcases Nat.lt_or_ge n 1291 with h1291 | h1291
  · exact exists_block_1271_1290 n h1271 (Nat.lt_succ_iff.mp h1291)
  exact exists_block_1291_1300 n h1291 hN

def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1300 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_mse_5099977_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1300 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_mse_5099977_R1_H2_R1_H2_R1
