module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_850 : 850 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 850 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_851 : 851 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 851 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_852 : 852 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 852 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_853 : 853 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 853 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_854 : 854 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 854 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_855 : 855 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 855 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_856 : 856 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 856 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_857 : 857 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 857 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_858 : 858 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 858 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_859 : 859 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 859 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_860 : 860 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 860 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_861 : 861 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 861 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_862 : 862 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 862 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_863 : 863 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 863 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_864 : 864 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 864 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_865 : 865 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 865 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_866 : 866 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 866 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_867 : 867 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 867 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_868 : 868 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 868 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_869 : 869 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 869 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_870 : 870 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 870 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_871 : 871 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 871 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_872 : 872 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 872 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_873 : 873 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 873 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_874 : 874 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 874 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk34 : ∀ i ∈ List.range' 850 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 850 ∨ i = 851 ∨ i = 852 ∨ i = 853 ∨ i = 854 ∨ i = 855 ∨ i = 856 ∨ i = 857 ∨ i = 858 ∨ i = 859 ∨ i = 860 ∨ i = 861 ∨ i = 862 ∨ i = 863 ∨ i = 864 ∨ i = 865 ∨ i = 866 ∨ i = 867 ∨ i = 868 ∨ i = 869 ∨ i = 870 ∨ i = 871 ∨ i = 872 ∨ i = 873 ∨ i = 874 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_850, cov13_851, cov13_852, cov13_853, cov13_854, cov13_855, cov13_856, cov13_857, cov13_858, cov13_859, cov13_860, cov13_861, cov13_862, cov13_863, cov13_864, cov13_865, cov13_866, cov13_867, cov13_868, cov13_869, cov13_870, cov13_871, cov13_872, cov13_873, cov13_874]

end SymPlGH.Paper.Census
