module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1275 : 1275 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1275 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1276 : 1276 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1276 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1277 : 1277 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1277 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1278 : 1278 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1278 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1279 : 1279 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1279 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1280 : 1280 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1280 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1281 : 1281 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1281 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1282 : 1282 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1282 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1283 : 1283 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1283 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1284 : 1284 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1284 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1285 : 1285 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1285 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1286 : 1286 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1286 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1287 : 1287 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1287 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1288 : 1288 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1288 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1289 : 1289 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1289 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1290 : 1290 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1290 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1291 : 1291 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1291 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1292 : 1292 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1292 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1293 : 1293 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1293 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1294 : 1294 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1294 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1295 : 1295 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1295 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1296 : 1296 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1296 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1297 : 1297 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1297 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1298 : 1298 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1298 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1299 : 1299 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1299 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk51 : ∀ i ∈ List.range' 1275 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1275 ∨ i = 1276 ∨ i = 1277 ∨ i = 1278 ∨ i = 1279 ∨ i = 1280 ∨ i = 1281 ∨ i = 1282 ∨ i = 1283 ∨ i = 1284 ∨ i = 1285 ∨ i = 1286 ∨ i = 1287 ∨ i = 1288 ∨ i = 1289 ∨ i = 1290 ∨ i = 1291 ∨ i = 1292 ∨ i = 1293 ∨ i = 1294 ∨ i = 1295 ∨ i = 1296 ∨ i = 1297 ∨ i = 1298 ∨ i = 1299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1275, cov13_1276, cov13_1277, cov13_1278, cov13_1279, cov13_1280, cov13_1281, cov13_1282, cov13_1283, cov13_1284, cov13_1285, cov13_1286, cov13_1287, cov13_1288, cov13_1289, cov13_1290, cov13_1291, cov13_1292, cov13_1293, cov13_1294, cov13_1295, cov13_1296, cov13_1297, cov13_1298, cov13_1299]

end SymPlGH.Paper.Census
