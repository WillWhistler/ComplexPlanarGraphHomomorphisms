module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3975 : 3975 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3975 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3976 : 3976 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3976 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3977 : 3977 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3977 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3978 : 3978 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3978 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3979 : 3979 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3979 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3980 : 3980 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3980 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3981 : 3981 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3981 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3982 : 3982 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3982 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3983 : 3983 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3983 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3984 : 3984 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3984 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3985 : 3985 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3985 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3986 : 3986 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3986 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3987 : 3987 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3987 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 25 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3988 : 3988 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3988 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3989 : 3989 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3989 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3990 : 3990 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3990 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3991 : 3991 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3991 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3992 : 3992 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3992 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3993 : 3993 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3993 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3994 : 3994 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3994 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3995 : 3995 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3995 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3996 : 3996 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3996 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3997 : 3997 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3997 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3998 : 3998 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3998 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3999 : 3999 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3999 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk159 : ∀ i ∈ List.range' 3975 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3975 ∨ i = 3976 ∨ i = 3977 ∨ i = 3978 ∨ i = 3979 ∨ i = 3980 ∨ i = 3981 ∨ i = 3982 ∨ i = 3983 ∨ i = 3984 ∨ i = 3985 ∨ i = 3986 ∨ i = 3987 ∨ i = 3988 ∨ i = 3989 ∨ i = 3990 ∨ i = 3991 ∨ i = 3992 ∨ i = 3993 ∨ i = 3994 ∨ i = 3995 ∨ i = 3996 ∨ i = 3997 ∨ i = 3998 ∨ i = 3999 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3975, cov13_3976, cov13_3977, cov13_3978, cov13_3979, cov13_3980, cov13_3981, cov13_3982, cov13_3983, cov13_3984, cov13_3985, cov13_3986, cov13_3987, cov13_3988, cov13_3989, cov13_3990, cov13_3991, cov13_3992, cov13_3993, cov13_3994, cov13_3995, cov13_3996, cov13_3997, cov13_3998, cov13_3999]

end SymPlGH.Paper.Census
