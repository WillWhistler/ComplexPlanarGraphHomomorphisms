module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3875 : 3875 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3875 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3876 : 3876 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3876 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3877 : 3877 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3877 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3878 : 3878 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3878 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3879 : 3879 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3879 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3880 : 3880 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3880 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 63 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3881 : 3881 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3881 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3882 : 3882 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3882 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3883 : 3883 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3883 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3884 : 3884 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3884 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3885 : 3885 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3885 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3886 : 3886 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3886 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3887 : 3887 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3887 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3888 : 3888 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3888 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3889 : 3889 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3889 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3890 : 3890 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3890 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3891 : 3891 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3891 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3892 : 3892 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3892 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3893 : 3893 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3893 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3894 : 3894 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3894 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3895 : 3895 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3895 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3896 : 3896 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3896 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3897 : 3897 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3897 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3898 : 3898 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3898 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3899 : 3899 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3899 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk155 : ∀ i ∈ List.range' 3875 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3875 ∨ i = 3876 ∨ i = 3877 ∨ i = 3878 ∨ i = 3879 ∨ i = 3880 ∨ i = 3881 ∨ i = 3882 ∨ i = 3883 ∨ i = 3884 ∨ i = 3885 ∨ i = 3886 ∨ i = 3887 ∨ i = 3888 ∨ i = 3889 ∨ i = 3890 ∨ i = 3891 ∨ i = 3892 ∨ i = 3893 ∨ i = 3894 ∨ i = 3895 ∨ i = 3896 ∨ i = 3897 ∨ i = 3898 ∨ i = 3899 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3875, cov13_3876, cov13_3877, cov13_3878, cov13_3879, cov13_3880, cov13_3881, cov13_3882, cov13_3883, cov13_3884, cov13_3885, cov13_3886, cov13_3887, cov13_3888, cov13_3889, cov13_3890, cov13_3891, cov13_3892, cov13_3893, cov13_3894, cov13_3895, cov13_3896, cov13_3897, cov13_3898, cov13_3899]

end SymPlGH.Paper.Census
