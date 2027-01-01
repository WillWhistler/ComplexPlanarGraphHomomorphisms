module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3650 : 3650 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3650 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3651 : 3651 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3651 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3652 : 3652 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3652 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3653 : 3653 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3653 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3654 : 3654 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3654 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3655 : 3655 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3655 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3656 : 3656 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3656 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 179 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3657 : 3657 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3657 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3658 : 3658 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3658 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3659 : 3659 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3659 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3660 : 3660 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3660 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3661 : 3661 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3661 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 20 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3662 : 3662 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3662 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3663 : 3663 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3663 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3664 : 3664 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3664 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3665 : 3665 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3665 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3666 : 3666 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3666 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3667 : 3667 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3667 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3668 : 3668 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3668 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3669 : 3669 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3669 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3670 : 3670 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3670 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3671 : 3671 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3671 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3672 : 3672 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3672 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3673 : 3673 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3673 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3674 : 3674 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3674 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk146 : ∀ i ∈ List.range' 3650 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3650 ∨ i = 3651 ∨ i = 3652 ∨ i = 3653 ∨ i = 3654 ∨ i = 3655 ∨ i = 3656 ∨ i = 3657 ∨ i = 3658 ∨ i = 3659 ∨ i = 3660 ∨ i = 3661 ∨ i = 3662 ∨ i = 3663 ∨ i = 3664 ∨ i = 3665 ∨ i = 3666 ∨ i = 3667 ∨ i = 3668 ∨ i = 3669 ∨ i = 3670 ∨ i = 3671 ∨ i = 3672 ∨ i = 3673 ∨ i = 3674 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3650, cov13_3651, cov13_3652, cov13_3653, cov13_3654, cov13_3655, cov13_3656, cov13_3657, cov13_3658, cov13_3659, cov13_3660, cov13_3661, cov13_3662, cov13_3663, cov13_3664, cov13_3665, cov13_3666, cov13_3667, cov13_3668, cov13_3669, cov13_3670, cov13_3671, cov13_3672, cov13_3673, cov13_3674]

end SymPlGH.Paper.Census
