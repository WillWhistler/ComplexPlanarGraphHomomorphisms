module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1775 : 1775 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1775 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1776 : 1776 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1776 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1777 : 1777 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1777 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1778 : 1778 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1778 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1779 : 1779 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1779 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1780 : 1780 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1780 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1781 : 1781 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1781 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1782 : 1782 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1782 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1783 : 1783 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1783 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1784 : 1784 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1784 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1785 : 1785 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1785 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1786 : 1786 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1786 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1787 : 1787 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1787 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1788 : 1788 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1788 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1789 : 1789 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1789 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1790 : 1790 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1790 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1791 : 1791 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1791 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1792 : 1792 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1792 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1793 : 1793 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1793 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1794 : 1794 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1794 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1795 : 1795 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1795 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1796 : 1796 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1796 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1797 : 1797 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1797 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1798 : 1798 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1798 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1799 : 1799 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1799 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk71 : ∀ i ∈ List.range' 1775 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1775 ∨ i = 1776 ∨ i = 1777 ∨ i = 1778 ∨ i = 1779 ∨ i = 1780 ∨ i = 1781 ∨ i = 1782 ∨ i = 1783 ∨ i = 1784 ∨ i = 1785 ∨ i = 1786 ∨ i = 1787 ∨ i = 1788 ∨ i = 1789 ∨ i = 1790 ∨ i = 1791 ∨ i = 1792 ∨ i = 1793 ∨ i = 1794 ∨ i = 1795 ∨ i = 1796 ∨ i = 1797 ∨ i = 1798 ∨ i = 1799 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1775, cov13_1776, cov13_1777, cov13_1778, cov13_1779, cov13_1780, cov13_1781, cov13_1782, cov13_1783, cov13_1784, cov13_1785, cov13_1786, cov13_1787, cov13_1788, cov13_1789, cov13_1790, cov13_1791, cov13_1792, cov13_1793, cov13_1794, cov13_1795, cov13_1796, cov13_1797, cov13_1798, cov13_1799]

end SymPlGH.Paper.Census
