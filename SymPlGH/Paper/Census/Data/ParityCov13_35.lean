module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_875 : 875 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 875 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_876 : 876 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 876 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_877 : 877 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 877 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_878 : 878 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 878 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_879 : 879 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 879 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_880 : 880 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 880 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_881 : 881 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 881 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_882 : 882 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 882 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_883 : 883 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 883 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_884 : 884 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 884 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_885 : 885 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 885 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_886 : 886 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 886 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_887 : 887 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 887 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_888 : 888 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 888 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_889 : 889 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 889 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_890 : 890 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 890 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_891 : 891 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 891 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_892 : 892 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 892 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_893 : 893 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 893 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_894 : 894 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 894 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_895 : 895 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 895 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_896 : 896 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 896 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_897 : 897 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 897 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_898 : 898 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 898 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_899 : 899 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 899 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk35 : ∀ i ∈ List.range' 875 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 875 ∨ i = 876 ∨ i = 877 ∨ i = 878 ∨ i = 879 ∨ i = 880 ∨ i = 881 ∨ i = 882 ∨ i = 883 ∨ i = 884 ∨ i = 885 ∨ i = 886 ∨ i = 887 ∨ i = 888 ∨ i = 889 ∨ i = 890 ∨ i = 891 ∨ i = 892 ∨ i = 893 ∨ i = 894 ∨ i = 895 ∨ i = 896 ∨ i = 897 ∨ i = 898 ∨ i = 899 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_875, cov13_876, cov13_877, cov13_878, cov13_879, cov13_880, cov13_881, cov13_882, cov13_883, cov13_884, cov13_885, cov13_886, cov13_887, cov13_888, cov13_889, cov13_890, cov13_891, cov13_892, cov13_893, cov13_894, cov13_895, cov13_896, cov13_897, cov13_898, cov13_899]

end SymPlGH.Paper.Census
