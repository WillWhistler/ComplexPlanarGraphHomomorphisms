module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2975 : 2975 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2975 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2976 : 2976 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2976 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2977 : 2977 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2977 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2978 : 2978 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2978 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2979 : 2979 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2979 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2980 : 2980 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2980 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2981 : 2981 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2981 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2982 : 2982 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2982 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2983 : 2983 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2983 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2984 : 2984 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2984 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_62.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub62 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2985 : 2985 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2985 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2986 : 2986 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2986 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2987 : 2987 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2987 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2988 : 2988 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2988 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2989 : 2989 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2989 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2990 : 2990 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2990 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2991 : 2991 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2991 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2992 : 2992 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2992 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2993 : 2993 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2993 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2994 : 2994 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2994 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2995 : 2995 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2995 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2996 : 2996 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2996 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2997 : 2997 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2997 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2998 : 2998 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2998 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2999 : 2999 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2999 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk119 : ∀ i ∈ List.range' 2975 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2975 ∨ i = 2976 ∨ i = 2977 ∨ i = 2978 ∨ i = 2979 ∨ i = 2980 ∨ i = 2981 ∨ i = 2982 ∨ i = 2983 ∨ i = 2984 ∨ i = 2985 ∨ i = 2986 ∨ i = 2987 ∨ i = 2988 ∨ i = 2989 ∨ i = 2990 ∨ i = 2991 ∨ i = 2992 ∨ i = 2993 ∨ i = 2994 ∨ i = 2995 ∨ i = 2996 ∨ i = 2997 ∨ i = 2998 ∨ i = 2999 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2975, cov13_2976, cov13_2977, cov13_2978, cov13_2979, cov13_2980, cov13_2981, cov13_2982, cov13_2983, cov13_2984, cov13_2985, cov13_2986, cov13_2987, cov13_2988, cov13_2989, cov13_2990, cov13_2991, cov13_2992, cov13_2993, cov13_2994, cov13_2995, cov13_2996, cov13_2997, cov13_2998, cov13_2999]

end SymPlGH.Paper.Census
