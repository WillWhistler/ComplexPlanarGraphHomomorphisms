module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3750 : 3750 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3750 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3751 : 3751 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3751 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3752 : 3752 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3752 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3753 : 3753 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3753 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3754 : 3754 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3754 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3755 : 3755 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3755 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3756 : 3756 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3756 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3757 : 3757 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3757 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3758 : 3758 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3758 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3759 : 3759 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3759 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3760 : 3760 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3760 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3761 : 3761 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3761 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3762 : 3762 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3762 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3763 : 3763 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3763 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3764 : 3764 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3764 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3765 : 3765 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3765 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3766 : 3766 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3766 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3767 : 3767 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3767 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 25 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3768 : 3768 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3768 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3769 : 3769 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3769 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3770 : 3770 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3770 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3771 : 3771 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3771 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 105 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3772 : 3772 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3772 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3773 : 3773 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3773 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3774 : 3774 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3774 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk150 : ∀ i ∈ List.range' 3750 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3750 ∨ i = 3751 ∨ i = 3752 ∨ i = 3753 ∨ i = 3754 ∨ i = 3755 ∨ i = 3756 ∨ i = 3757 ∨ i = 3758 ∨ i = 3759 ∨ i = 3760 ∨ i = 3761 ∨ i = 3762 ∨ i = 3763 ∨ i = 3764 ∨ i = 3765 ∨ i = 3766 ∨ i = 3767 ∨ i = 3768 ∨ i = 3769 ∨ i = 3770 ∨ i = 3771 ∨ i = 3772 ∨ i = 3773 ∨ i = 3774 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3750, cov13_3751, cov13_3752, cov13_3753, cov13_3754, cov13_3755, cov13_3756, cov13_3757, cov13_3758, cov13_3759, cov13_3760, cov13_3761, cov13_3762, cov13_3763, cov13_3764, cov13_3765, cov13_3766, cov13_3767, cov13_3768, cov13_3769, cov13_3770, cov13_3771, cov13_3772, cov13_3773, cov13_3774]

end SymPlGH.Paper.Census
