module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1675 : 1675 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1675 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1676 : 1676 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1676 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1677 : 1677 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1677 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1678 : 1678 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1678 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1679 : 1679 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1679 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1680 : 1680 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1680 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1681 : 1681 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1681 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1682 : 1682 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1682 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1683 : 1683 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1683 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1684 : 1684 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1684 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1685 : 1685 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1685 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1686 : 1686 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1686 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1687 : 1687 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1687 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 72 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1688 : 1688 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1688 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1689 : 1689 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1689 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1690 : 1690 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1690 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1691 : 1691 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1691 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1692 : 1692 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1692 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1693 : 1693 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1693 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1694 : 1694 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1694 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1695 : 1695 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1695 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1696 : 1696 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1696 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1697 : 1697 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1697 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1698 : 1698 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1698 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1699 : 1699 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1699 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk67 : ∀ i ∈ List.range' 1675 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1675 ∨ i = 1676 ∨ i = 1677 ∨ i = 1678 ∨ i = 1679 ∨ i = 1680 ∨ i = 1681 ∨ i = 1682 ∨ i = 1683 ∨ i = 1684 ∨ i = 1685 ∨ i = 1686 ∨ i = 1687 ∨ i = 1688 ∨ i = 1689 ∨ i = 1690 ∨ i = 1691 ∨ i = 1692 ∨ i = 1693 ∨ i = 1694 ∨ i = 1695 ∨ i = 1696 ∨ i = 1697 ∨ i = 1698 ∨ i = 1699 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1675, cov13_1676, cov13_1677, cov13_1678, cov13_1679, cov13_1680, cov13_1681, cov13_1682, cov13_1683, cov13_1684, cov13_1685, cov13_1686, cov13_1687, cov13_1688, cov13_1689, cov13_1690, cov13_1691, cov13_1692, cov13_1693, cov13_1694, cov13_1695, cov13_1696, cov13_1697, cov13_1698, cov13_1699]

end SymPlGH.Paper.Census
