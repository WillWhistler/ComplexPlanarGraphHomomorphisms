module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1550 : 1550 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1550 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1551 : 1551 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1551 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1552 : 1552 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1552 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1553 : 1553 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1553 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1554 : 1554 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1554 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1555 : 1555 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1555 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1556 : 1556 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1556 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1557 : 1557 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1557 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1558 : 1558 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1558 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1559 : 1559 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1559 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1560 : 1560 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1560 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1561 : 1561 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1561 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1562 : 1562 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1562 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1563 : 1563 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1563 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1564 : 1564 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1564 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1565 : 1565 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1565 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1566 : 1566 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1566 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1567 : 1567 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1567 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1568 : 1568 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1568 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1569 : 1569 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1569 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1570 : 1570 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1570 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1571 : 1571 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1571 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1572 : 1572 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1572 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1573 : 1573 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1573 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1574 : 1574 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1574 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk62 : ∀ i ∈ List.range' 1550 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1550 ∨ i = 1551 ∨ i = 1552 ∨ i = 1553 ∨ i = 1554 ∨ i = 1555 ∨ i = 1556 ∨ i = 1557 ∨ i = 1558 ∨ i = 1559 ∨ i = 1560 ∨ i = 1561 ∨ i = 1562 ∨ i = 1563 ∨ i = 1564 ∨ i = 1565 ∨ i = 1566 ∨ i = 1567 ∨ i = 1568 ∨ i = 1569 ∨ i = 1570 ∨ i = 1571 ∨ i = 1572 ∨ i = 1573 ∨ i = 1574 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1550, cov13_1551, cov13_1552, cov13_1553, cov13_1554, cov13_1555, cov13_1556, cov13_1557, cov13_1558, cov13_1559, cov13_1560, cov13_1561, cov13_1562, cov13_1563, cov13_1564, cov13_1565, cov13_1566, cov13_1567, cov13_1568, cov13_1569, cov13_1570, cov13_1571, cov13_1572, cov13_1573, cov13_1574]

end SymPlGH.Paper.Census
