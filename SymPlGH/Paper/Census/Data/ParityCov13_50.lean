module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1250 : 1250 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1250 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1251 : 1251 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1251 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 65 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1252 : 1252 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1252 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1253 : 1253 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1253 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1254 : 1254 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1254 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1255 : 1255 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1255 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1256 : 1256 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1256 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1257 : 1257 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1257 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1258 : 1258 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1258 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1259 : 1259 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1259 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1260 : 1260 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1260 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1261 : 1261 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1261 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1262 : 1262 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1262 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1263 : 1263 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1263 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1264 : 1264 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1264 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1265 : 1265 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1265 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1266 : 1266 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1266 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1267 : 1267 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1267 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1268 : 1268 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1268 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1269 : 1269 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1269 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1270 : 1270 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1270 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 178 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1271 : 1271 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1271 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1272 : 1272 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1272 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1273 : 1273 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1273 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1274 : 1274 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1274 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk50 : ∀ i ∈ List.range' 1250 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1250 ∨ i = 1251 ∨ i = 1252 ∨ i = 1253 ∨ i = 1254 ∨ i = 1255 ∨ i = 1256 ∨ i = 1257 ∨ i = 1258 ∨ i = 1259 ∨ i = 1260 ∨ i = 1261 ∨ i = 1262 ∨ i = 1263 ∨ i = 1264 ∨ i = 1265 ∨ i = 1266 ∨ i = 1267 ∨ i = 1268 ∨ i = 1269 ∨ i = 1270 ∨ i = 1271 ∨ i = 1272 ∨ i = 1273 ∨ i = 1274 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1250, cov13_1251, cov13_1252, cov13_1253, cov13_1254, cov13_1255, cov13_1256, cov13_1257, cov13_1258, cov13_1259, cov13_1260, cov13_1261, cov13_1262, cov13_1263, cov13_1264, cov13_1265, cov13_1266, cov13_1267, cov13_1268, cov13_1269, cov13_1270, cov13_1271, cov13_1272, cov13_1273, cov13_1274]

end SymPlGH.Paper.Census
