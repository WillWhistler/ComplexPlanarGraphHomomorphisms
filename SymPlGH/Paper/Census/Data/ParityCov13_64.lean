module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1600 : 1600 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1600 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1601 : 1601 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1601 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1602 : 1602 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1602 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1603 : 1603 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1603 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1604 : 1604 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1604 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1605 : 1605 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1605 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1606 : 1606 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1606 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1607 : 1607 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1607 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1608 : 1608 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1608 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1609 : 1609 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1609 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1610 : 1610 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1610 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1611 : 1611 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1611 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1612 : 1612 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1612 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1613 : 1613 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1613 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1614 : 1614 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1614 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1615 : 1615 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1615 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1616 : 1616 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1616 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1617 : 1617 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1617 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1618 : 1618 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1618 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1619 : 1619 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1619 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1620 : 1620 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1620 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1621 : 1621 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1621 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1622 : 1622 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1622 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1623 : 1623 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1623 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1624 : 1624 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1624 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk64 : ∀ i ∈ List.range' 1600 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1600 ∨ i = 1601 ∨ i = 1602 ∨ i = 1603 ∨ i = 1604 ∨ i = 1605 ∨ i = 1606 ∨ i = 1607 ∨ i = 1608 ∨ i = 1609 ∨ i = 1610 ∨ i = 1611 ∨ i = 1612 ∨ i = 1613 ∨ i = 1614 ∨ i = 1615 ∨ i = 1616 ∨ i = 1617 ∨ i = 1618 ∨ i = 1619 ∨ i = 1620 ∨ i = 1621 ∨ i = 1622 ∨ i = 1623 ∨ i = 1624 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1600, cov13_1601, cov13_1602, cov13_1603, cov13_1604, cov13_1605, cov13_1606, cov13_1607, cov13_1608, cov13_1609, cov13_1610, cov13_1611, cov13_1612, cov13_1613, cov13_1614, cov13_1615, cov13_1616, cov13_1617, cov13_1618, cov13_1619, cov13_1620, cov13_1621, cov13_1622, cov13_1623, cov13_1624]

end SymPlGH.Paper.Census
