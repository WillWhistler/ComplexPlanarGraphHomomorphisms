module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1350 : 1350 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1350 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1351 : 1351 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1351 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1352 : 1352 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1352 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1353 : 1353 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1353 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1354 : 1354 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1354 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1355 : 1355 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1355 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1356 : 1356 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1356 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1357 : 1357 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1357 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1358 : 1358 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1358 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1359 : 1359 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1359 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1360 : 1360 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1360 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1361 : 1361 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1361 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1362 : 1362 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1362 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1363 : 1363 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1363 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1364 : 1364 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1364 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1365 : 1365 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1365 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1366 : 1366 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1366 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1367 : 1367 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1367 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1368 : 1368 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1368 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1369 : 1369 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1369 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1370 : 1370 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1370 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1371 : 1371 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1371 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1372 : 1372 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1372 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1373 : 1373 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1373 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1374 : 1374 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1374 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk54 : ∀ i ∈ List.range' 1350 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1350 ∨ i = 1351 ∨ i = 1352 ∨ i = 1353 ∨ i = 1354 ∨ i = 1355 ∨ i = 1356 ∨ i = 1357 ∨ i = 1358 ∨ i = 1359 ∨ i = 1360 ∨ i = 1361 ∨ i = 1362 ∨ i = 1363 ∨ i = 1364 ∨ i = 1365 ∨ i = 1366 ∨ i = 1367 ∨ i = 1368 ∨ i = 1369 ∨ i = 1370 ∨ i = 1371 ∨ i = 1372 ∨ i = 1373 ∨ i = 1374 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1350, cov13_1351, cov13_1352, cov13_1353, cov13_1354, cov13_1355, cov13_1356, cov13_1357, cov13_1358, cov13_1359, cov13_1360, cov13_1361, cov13_1362, cov13_1363, cov13_1364, cov13_1365, cov13_1366, cov13_1367, cov13_1368, cov13_1369, cov13_1370, cov13_1371, cov13_1372, cov13_1373, cov13_1374]

end SymPlGH.Paper.Census
