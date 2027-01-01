module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1425 : 1425 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1425 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1426 : 1426 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1426 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1427 : 1427 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1427 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1428 : 1428 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1428 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1429 : 1429 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1429 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1430 : 1430 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1430 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1431 : 1431 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1431 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1432 : 1432 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1432 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1433 : 1433 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1433 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1434 : 1434 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1434 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1435 : 1435 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1435 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1436 : 1436 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1436 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1437 : 1437 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1437 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1438 : 1438 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1438 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1439 : 1439 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1439 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1440 : 1440 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1440 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1441 : 1441 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1441 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1442 : 1442 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1442 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1443 : 1443 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1443 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1444 : 1444 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1444 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1445 : 1445 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1445 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1446 : 1446 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1446 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1447 : 1447 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1447 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1448 : 1448 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1448 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1449 : 1449 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1449 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk57 : ∀ i ∈ List.range' 1425 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1425 ∨ i = 1426 ∨ i = 1427 ∨ i = 1428 ∨ i = 1429 ∨ i = 1430 ∨ i = 1431 ∨ i = 1432 ∨ i = 1433 ∨ i = 1434 ∨ i = 1435 ∨ i = 1436 ∨ i = 1437 ∨ i = 1438 ∨ i = 1439 ∨ i = 1440 ∨ i = 1441 ∨ i = 1442 ∨ i = 1443 ∨ i = 1444 ∨ i = 1445 ∨ i = 1446 ∨ i = 1447 ∨ i = 1448 ∨ i = 1449 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1425, cov13_1426, cov13_1427, cov13_1428, cov13_1429, cov13_1430, cov13_1431, cov13_1432, cov13_1433, cov13_1434, cov13_1435, cov13_1436, cov13_1437, cov13_1438, cov13_1439, cov13_1440, cov13_1441, cov13_1442, cov13_1443, cov13_1444, cov13_1445, cov13_1446, cov13_1447, cov13_1448, cov13_1449]

end SymPlGH.Paper.Census
