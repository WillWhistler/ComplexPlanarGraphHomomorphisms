module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3225 : 3225 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3225 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3226 : 3226 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3226 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3227 : 3227 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3227 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3228 : 3228 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3228 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3229 : 3229 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3229 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3230 : 3230 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3230 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3231 : 3231 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3231 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3232 : 3232 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3232 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3233 : 3233 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3233 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3234 : 3234 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3234 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3235 : 3235 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3235 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3236 : 3236 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3236 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3237 : 3237 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3237 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3238 : 3238 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3238 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3239 : 3239 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3239 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3240 : 3240 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3240 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3241 : 3241 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3241 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3242 : 3242 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3242 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3243 : 3243 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3243 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3244 : 3244 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3244 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3245 : 3245 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3245 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3246 : 3246 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3246 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3247 : 3247 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3247 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3248 : 3248 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3248 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3249 : 3249 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3249 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk129 : ∀ i ∈ List.range' 3225 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3225 ∨ i = 3226 ∨ i = 3227 ∨ i = 3228 ∨ i = 3229 ∨ i = 3230 ∨ i = 3231 ∨ i = 3232 ∨ i = 3233 ∨ i = 3234 ∨ i = 3235 ∨ i = 3236 ∨ i = 3237 ∨ i = 3238 ∨ i = 3239 ∨ i = 3240 ∨ i = 3241 ∨ i = 3242 ∨ i = 3243 ∨ i = 3244 ∨ i = 3245 ∨ i = 3246 ∨ i = 3247 ∨ i = 3248 ∨ i = 3249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3225, cov13_3226, cov13_3227, cov13_3228, cov13_3229, cov13_3230, cov13_3231, cov13_3232, cov13_3233, cov13_3234, cov13_3235, cov13_3236, cov13_3237, cov13_3238, cov13_3239, cov13_3240, cov13_3241, cov13_3242, cov13_3243, cov13_3244, cov13_3245, cov13_3246, cov13_3247, cov13_3248, cov13_3249]

end SymPlGH.Paper.Census
