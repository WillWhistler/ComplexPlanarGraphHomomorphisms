module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1525 : 1525 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1525 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1526 : 1526 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1526 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1527 : 1527 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1527 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1528 : 1528 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1528 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1529 : 1529 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1529 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1530 : 1530 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1530 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1531 : 1531 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1531 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1532 : 1532 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1532 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1533 : 1533 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1533 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1534 : 1534 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1534 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1535 : 1535 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1535 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1536 : 1536 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1536 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1537 : 1537 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1537 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1538 : 1538 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1538 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1539 : 1539 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1539 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1540 : 1540 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1540 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1541 : 1541 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1541 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1542 : 1542 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1542 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1543 : 1543 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1543 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1544 : 1544 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1544 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1545 : 1545 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1545 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1546 : 1546 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1546 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1547 : 1547 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1547 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1548 : 1548 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1548 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1549 : 1549 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1549 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk61 : ∀ i ∈ List.range' 1525 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1525 ∨ i = 1526 ∨ i = 1527 ∨ i = 1528 ∨ i = 1529 ∨ i = 1530 ∨ i = 1531 ∨ i = 1532 ∨ i = 1533 ∨ i = 1534 ∨ i = 1535 ∨ i = 1536 ∨ i = 1537 ∨ i = 1538 ∨ i = 1539 ∨ i = 1540 ∨ i = 1541 ∨ i = 1542 ∨ i = 1543 ∨ i = 1544 ∨ i = 1545 ∨ i = 1546 ∨ i = 1547 ∨ i = 1548 ∨ i = 1549 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1525, cov13_1526, cov13_1527, cov13_1528, cov13_1529, cov13_1530, cov13_1531, cov13_1532, cov13_1533, cov13_1534, cov13_1535, cov13_1536, cov13_1537, cov13_1538, cov13_1539, cov13_1540, cov13_1541, cov13_1542, cov13_1543, cov13_1544, cov13_1545, cov13_1546, cov13_1547, cov13_1548, cov13_1549]

end SymPlGH.Paper.Census
