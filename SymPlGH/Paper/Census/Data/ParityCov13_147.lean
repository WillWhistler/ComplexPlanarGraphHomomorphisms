module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3675 : 3675 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3675 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3676 : 3676 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3676 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3677 : 3677 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3677 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3678 : 3678 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3678 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3679 : 3679 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3679 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3680 : 3680 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3680 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3681 : 3681 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3681 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3682 : 3682 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3682 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3683 : 3683 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3683 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3684 : 3684 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3684 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3685 : 3685 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3685 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3686 : 3686 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3686 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3687 : 3687 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3687 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3688 : 3688 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3688 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3689 : 3689 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3689 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3690 : 3690 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3690 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3691 : 3691 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3691 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3692 : 3692 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3692 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3693 : 3693 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3693 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3694 : 3694 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3694 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 138 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3695 : 3695 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3695 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3696 : 3696 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3696 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3697 : 3697 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3697 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3698 : 3698 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3698 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3699 : 3699 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3699 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk147 : ∀ i ∈ List.range' 3675 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3675 ∨ i = 3676 ∨ i = 3677 ∨ i = 3678 ∨ i = 3679 ∨ i = 3680 ∨ i = 3681 ∨ i = 3682 ∨ i = 3683 ∨ i = 3684 ∨ i = 3685 ∨ i = 3686 ∨ i = 3687 ∨ i = 3688 ∨ i = 3689 ∨ i = 3690 ∨ i = 3691 ∨ i = 3692 ∨ i = 3693 ∨ i = 3694 ∨ i = 3695 ∨ i = 3696 ∨ i = 3697 ∨ i = 3698 ∨ i = 3699 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3675, cov13_3676, cov13_3677, cov13_3678, cov13_3679, cov13_3680, cov13_3681, cov13_3682, cov13_3683, cov13_3684, cov13_3685, cov13_3686, cov13_3687, cov13_3688, cov13_3689, cov13_3690, cov13_3691, cov13_3692, cov13_3693, cov13_3694, cov13_3695, cov13_3696, cov13_3697, cov13_3698, cov13_3699]

end SymPlGH.Paper.Census
