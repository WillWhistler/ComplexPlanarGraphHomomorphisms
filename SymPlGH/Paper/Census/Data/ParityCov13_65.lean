module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1625 : 1625 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1625 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1626 : 1626 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1626 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1627 : 1627 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1627 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1628 : 1628 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1628 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1629 : 1629 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1629 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1630 : 1630 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1630 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1631 : 1631 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1631 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1632 : 1632 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1632 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1633 : 1633 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1633 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1634 : 1634 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1634 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1635 : 1635 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1635 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1636 : 1636 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1636 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1637 : 1637 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1637 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1638 : 1638 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1638 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1639 : 1639 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1639 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 20 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1640 : 1640 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1640 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1641 : 1641 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1641 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1642 : 1642 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1642 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1643 : 1643 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1643 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1644 : 1644 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1644 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1645 : 1645 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1645 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 63 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1646 : 1646 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1646 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1647 : 1647 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1647 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1648 : 1648 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1648 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1649 : 1649 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1649 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk65 : ∀ i ∈ List.range' 1625 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1625 ∨ i = 1626 ∨ i = 1627 ∨ i = 1628 ∨ i = 1629 ∨ i = 1630 ∨ i = 1631 ∨ i = 1632 ∨ i = 1633 ∨ i = 1634 ∨ i = 1635 ∨ i = 1636 ∨ i = 1637 ∨ i = 1638 ∨ i = 1639 ∨ i = 1640 ∨ i = 1641 ∨ i = 1642 ∨ i = 1643 ∨ i = 1644 ∨ i = 1645 ∨ i = 1646 ∨ i = 1647 ∨ i = 1648 ∨ i = 1649 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1625, cov13_1626, cov13_1627, cov13_1628, cov13_1629, cov13_1630, cov13_1631, cov13_1632, cov13_1633, cov13_1634, cov13_1635, cov13_1636, cov13_1637, cov13_1638, cov13_1639, cov13_1640, cov13_1641, cov13_1642, cov13_1643, cov13_1644, cov13_1645, cov13_1646, cov13_1647, cov13_1648, cov13_1649]

end SymPlGH.Paper.Census
