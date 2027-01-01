module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3850 : 3850 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3850 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 140 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3851 : 3851 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3851 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3852 : 3852 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3852 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3853 : 3853 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3853 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3854 : 3854 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3854 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3855 : 3855 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3855 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3856 : 3856 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3856 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3857 : 3857 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3857 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3858 : 3858 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3858 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3859 : 3859 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3859 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3860 : 3860 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3860 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3861 : 3861 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3861 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3862 : 3862 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3862 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3863 : 3863 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3863 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3864 : 3864 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3864 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3865 : 3865 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3865 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3866 : 3866 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3866 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3867 : 3867 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3867 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3868 : 3868 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3868 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3869 : 3869 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3869 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3870 : 3870 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3870 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3871 : 3871 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3871 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3872 : 3872 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3872 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3873 : 3873 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3873 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3874 : 3874 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3874 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk154 : ∀ i ∈ List.range' 3850 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3850 ∨ i = 3851 ∨ i = 3852 ∨ i = 3853 ∨ i = 3854 ∨ i = 3855 ∨ i = 3856 ∨ i = 3857 ∨ i = 3858 ∨ i = 3859 ∨ i = 3860 ∨ i = 3861 ∨ i = 3862 ∨ i = 3863 ∨ i = 3864 ∨ i = 3865 ∨ i = 3866 ∨ i = 3867 ∨ i = 3868 ∨ i = 3869 ∨ i = 3870 ∨ i = 3871 ∨ i = 3872 ∨ i = 3873 ∨ i = 3874 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3850, cov13_3851, cov13_3852, cov13_3853, cov13_3854, cov13_3855, cov13_3856, cov13_3857, cov13_3858, cov13_3859, cov13_3860, cov13_3861, cov13_3862, cov13_3863, cov13_3864, cov13_3865, cov13_3866, cov13_3867, cov13_3868, cov13_3869, cov13_3870, cov13_3871, cov13_3872, cov13_3873, cov13_3874]

end SymPlGH.Paper.Census
