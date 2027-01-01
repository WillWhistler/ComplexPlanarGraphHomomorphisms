module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3825 : 3825 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3825 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3826 : 3826 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3826 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3827 : 3827 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3827 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3828 : 3828 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3828 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3829 : 3829 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3829 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3830 : 3830 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3830 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3831 : 3831 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3831 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3832 : 3832 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3832 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3833 : 3833 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3833 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3834 : 3834 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3834 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3835 : 3835 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3835 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3836 : 3836 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3836 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3837 : 3837 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3837 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3838 : 3838 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3838 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3839 : 3839 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3839 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_62.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub62 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3840 : 3840 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3840 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3841 : 3841 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3841 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3842 : 3842 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3842 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3843 : 3843 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3843 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3844 : 3844 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3844 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3845 : 3845 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3845 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3846 : 3846 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3846 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3847 : 3847 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3847 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3848 : 3848 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3848 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3849 : 3849 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3849 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk153 : ∀ i ∈ List.range' 3825 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3825 ∨ i = 3826 ∨ i = 3827 ∨ i = 3828 ∨ i = 3829 ∨ i = 3830 ∨ i = 3831 ∨ i = 3832 ∨ i = 3833 ∨ i = 3834 ∨ i = 3835 ∨ i = 3836 ∨ i = 3837 ∨ i = 3838 ∨ i = 3839 ∨ i = 3840 ∨ i = 3841 ∨ i = 3842 ∨ i = 3843 ∨ i = 3844 ∨ i = 3845 ∨ i = 3846 ∨ i = 3847 ∨ i = 3848 ∨ i = 3849 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3825, cov13_3826, cov13_3827, cov13_3828, cov13_3829, cov13_3830, cov13_3831, cov13_3832, cov13_3833, cov13_3834, cov13_3835, cov13_3836, cov13_3837, cov13_3838, cov13_3839, cov13_3840, cov13_3841, cov13_3842, cov13_3843, cov13_3844, cov13_3845, cov13_3846, cov13_3847, cov13_3848, cov13_3849]

end SymPlGH.Paper.Census
