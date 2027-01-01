module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3100 : 3100 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3100 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3101 : 3101 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3101 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3102 : 3102 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3102 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3103 : 3103 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3103 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3104 : 3104 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3104 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3105 : 3105 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3105 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3106 : 3106 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3106 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3107 : 3107 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3107 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3108 : 3108 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3108 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3109 : 3109 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3109 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3110 : 3110 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3110 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3111 : 3111 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3111 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3112 : 3112 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3112 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3113 : 3113 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3113 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3114 : 3114 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3114 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3115 : 3115 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3115 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3116 : 3116 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3116 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3117 : 3117 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3117 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3118 : 3118 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3118 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3119 : 3119 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3119 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3120 : 3120 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3120 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3121 : 3121 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3121 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3122 : 3122 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3122 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3123 : 3123 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3123 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3124 : 3124 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3124 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk124 : ∀ i ∈ List.range' 3100 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3100 ∨ i = 3101 ∨ i = 3102 ∨ i = 3103 ∨ i = 3104 ∨ i = 3105 ∨ i = 3106 ∨ i = 3107 ∨ i = 3108 ∨ i = 3109 ∨ i = 3110 ∨ i = 3111 ∨ i = 3112 ∨ i = 3113 ∨ i = 3114 ∨ i = 3115 ∨ i = 3116 ∨ i = 3117 ∨ i = 3118 ∨ i = 3119 ∨ i = 3120 ∨ i = 3121 ∨ i = 3122 ∨ i = 3123 ∨ i = 3124 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3100, cov13_3101, cov13_3102, cov13_3103, cov13_3104, cov13_3105, cov13_3106, cov13_3107, cov13_3108, cov13_3109, cov13_3110, cov13_3111, cov13_3112, cov13_3113, cov13_3114, cov13_3115, cov13_3116, cov13_3117, cov13_3118, cov13_3119, cov13_3120, cov13_3121, cov13_3122, cov13_3123, cov13_3124]

end SymPlGH.Paper.Census
