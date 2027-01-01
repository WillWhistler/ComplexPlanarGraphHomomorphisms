module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1450 : 1450 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1450 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1451 : 1451 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1451 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1452 : 1452 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1452 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1453 : 1453 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1453 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1454 : 1454 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1454 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1455 : 1455 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1455 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1456 : 1456 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1456 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1457 : 1457 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1457 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1458 : 1458 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1458 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1459 : 1459 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1459 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1460 : 1460 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1460 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1461 : 1461 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1461 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1462 : 1462 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1462 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1463 : 1463 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1463 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1464 : 1464 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1464 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 33 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1465 : 1465 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1465 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1466 : 1466 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1466 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1467 : 1467 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1467 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1468 : 1468 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1468 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1469 : 1469 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1469 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1470 : 1470 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1470 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1471 : 1471 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1471 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1472 : 1472 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1472 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1473 : 1473 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1473 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1474 : 1474 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1474 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk58 : ∀ i ∈ List.range' 1450 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1450 ∨ i = 1451 ∨ i = 1452 ∨ i = 1453 ∨ i = 1454 ∨ i = 1455 ∨ i = 1456 ∨ i = 1457 ∨ i = 1458 ∨ i = 1459 ∨ i = 1460 ∨ i = 1461 ∨ i = 1462 ∨ i = 1463 ∨ i = 1464 ∨ i = 1465 ∨ i = 1466 ∨ i = 1467 ∨ i = 1468 ∨ i = 1469 ∨ i = 1470 ∨ i = 1471 ∨ i = 1472 ∨ i = 1473 ∨ i = 1474 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1450, cov13_1451, cov13_1452, cov13_1453, cov13_1454, cov13_1455, cov13_1456, cov13_1457, cov13_1458, cov13_1459, cov13_1460, cov13_1461, cov13_1462, cov13_1463, cov13_1464, cov13_1465, cov13_1466, cov13_1467, cov13_1468, cov13_1469, cov13_1470, cov13_1471, cov13_1472, cov13_1473, cov13_1474]

end SymPlGH.Paper.Census
