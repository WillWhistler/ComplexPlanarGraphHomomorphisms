module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3625 : 3625 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3625 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3626 : 3626 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3626 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3627 : 3627 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3627 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3628 : 3628 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3628 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3629 : 3629 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3629 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3630 : 3630 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3630 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3631 : 3631 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3631 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3632 : 3632 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3632 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3633 : 3633 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3633 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3634 : 3634 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3634 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3635 : 3635 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3635 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3636 : 3636 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3636 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3637 : 3637 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3637 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3638 : 3638 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3638 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3639 : 3639 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3639 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 33 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3640 : 3640 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3640 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3641 : 3641 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3641 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3642 : 3642 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3642 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3643 : 3643 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3643 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3644 : 3644 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3644 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3645 : 3645 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3645 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3646 : 3646 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3646 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3647 : 3647 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3647 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3648 : 3648 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3648 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3649 : 3649 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3649 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk145 : ∀ i ∈ List.range' 3625 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3625 ∨ i = 3626 ∨ i = 3627 ∨ i = 3628 ∨ i = 3629 ∨ i = 3630 ∨ i = 3631 ∨ i = 3632 ∨ i = 3633 ∨ i = 3634 ∨ i = 3635 ∨ i = 3636 ∨ i = 3637 ∨ i = 3638 ∨ i = 3639 ∨ i = 3640 ∨ i = 3641 ∨ i = 3642 ∨ i = 3643 ∨ i = 3644 ∨ i = 3645 ∨ i = 3646 ∨ i = 3647 ∨ i = 3648 ∨ i = 3649 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3625, cov13_3626, cov13_3627, cov13_3628, cov13_3629, cov13_3630, cov13_3631, cov13_3632, cov13_3633, cov13_3634, cov13_3635, cov13_3636, cov13_3637, cov13_3638, cov13_3639, cov13_3640, cov13_3641, cov13_3642, cov13_3643, cov13_3644, cov13_3645, cov13_3646, cov13_3647, cov13_3648, cov13_3649]

end SymPlGH.Paper.Census
