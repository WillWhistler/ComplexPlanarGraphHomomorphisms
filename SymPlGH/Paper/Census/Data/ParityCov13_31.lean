module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_775 : 775 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 775 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_776 : 776 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 776 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_777 : 777 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 777 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 33 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_778 : 778 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 778 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_779 : 779 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 779 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_780 : 780 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 780 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_781 : 781 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 781 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_782 : 782 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 782 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_783 : 783 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 783 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_784 : 784 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 784 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_785 : 785 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 785 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_786 : 786 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 786 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_787 : 787 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 787 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_788 : 788 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 788 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_789 : 789 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 789 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_790 : 790 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 790 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_791 : 791 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 791 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_792 : 792 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 792 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_793 : 793 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 793 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_794 : 794 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 794 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_795 : 795 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 795 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_796 : 796 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 796 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_797 : 797 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 797 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_798 : 798 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 798 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_799 : 799 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 799 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk31 : ∀ i ∈ List.range' 775 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 775 ∨ i = 776 ∨ i = 777 ∨ i = 778 ∨ i = 779 ∨ i = 780 ∨ i = 781 ∨ i = 782 ∨ i = 783 ∨ i = 784 ∨ i = 785 ∨ i = 786 ∨ i = 787 ∨ i = 788 ∨ i = 789 ∨ i = 790 ∨ i = 791 ∨ i = 792 ∨ i = 793 ∨ i = 794 ∨ i = 795 ∨ i = 796 ∨ i = 797 ∨ i = 798 ∨ i = 799 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_775, cov13_776, cov13_777, cov13_778, cov13_779, cov13_780, cov13_781, cov13_782, cov13_783, cov13_784, cov13_785, cov13_786, cov13_787, cov13_788, cov13_789, cov13_790, cov13_791, cov13_792, cov13_793, cov13_794, cov13_795, cov13_796, cov13_797, cov13_798, cov13_799]

end SymPlGH.Paper.Census
