module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3775 : 3775 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3775 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3776 : 3776 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3776 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3777 : 3777 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3777 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3778 : 3778 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3778 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 69 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3779 : 3779 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3779 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3780 : 3780 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3780 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3781 : 3781 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3781 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3782 : 3782 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3782 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3783 : 3783 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3783 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 181 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3784 : 3784 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3784 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3785 : 3785 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3785 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3786 : 3786 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3786 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3787 : 3787 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3787 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3788 : 3788 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3788 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_62.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub62 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3789 : 3789 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3789 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3790 : 3790 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3790 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3791 : 3791 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3791 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3792 : 3792 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3792 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3793 : 3793 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3793 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3794 : 3794 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3794 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3795 : 3795 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3795 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3796 : 3796 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3796 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3797 : 3797 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3797 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3798 : 3798 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3798 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3799 : 3799 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3799 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk151 : ∀ i ∈ List.range' 3775 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3775 ∨ i = 3776 ∨ i = 3777 ∨ i = 3778 ∨ i = 3779 ∨ i = 3780 ∨ i = 3781 ∨ i = 3782 ∨ i = 3783 ∨ i = 3784 ∨ i = 3785 ∨ i = 3786 ∨ i = 3787 ∨ i = 3788 ∨ i = 3789 ∨ i = 3790 ∨ i = 3791 ∨ i = 3792 ∨ i = 3793 ∨ i = 3794 ∨ i = 3795 ∨ i = 3796 ∨ i = 3797 ∨ i = 3798 ∨ i = 3799 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3775, cov13_3776, cov13_3777, cov13_3778, cov13_3779, cov13_3780, cov13_3781, cov13_3782, cov13_3783, cov13_3784, cov13_3785, cov13_3786, cov13_3787, cov13_3788, cov13_3789, cov13_3790, cov13_3791, cov13_3792, cov13_3793, cov13_3794, cov13_3795, cov13_3796, cov13_3797, cov13_3798, cov13_3799]

end SymPlGH.Paper.Census
