module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3200 : 3200 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3200 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3201 : 3201 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3201 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3202 : 3202 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3202 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3203 : 3203 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3203 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3204 : 3204 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3204 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3205 : 3205 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3205 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3206 : 3206 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3206 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3207 : 3207 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3207 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3208 : 3208 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3208 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3209 : 3209 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3209 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3210 : 3210 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3210 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3211 : 3211 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3211 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3212 : 3212 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3212 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3213 : 3213 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3213 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3214 : 3214 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3214 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3215 : 3215 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3215 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3216 : 3216 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3216 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3217 : 3217 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3217 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3218 : 3218 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3218 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3219 : 3219 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3219 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3220 : 3220 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3220 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3221 : 3221 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3221 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3222 : 3222 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3222 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3223 : 3223 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3223 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 29 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3224 : 3224 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3224 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk128 : ∀ i ∈ List.range' 3200 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3200 ∨ i = 3201 ∨ i = 3202 ∨ i = 3203 ∨ i = 3204 ∨ i = 3205 ∨ i = 3206 ∨ i = 3207 ∨ i = 3208 ∨ i = 3209 ∨ i = 3210 ∨ i = 3211 ∨ i = 3212 ∨ i = 3213 ∨ i = 3214 ∨ i = 3215 ∨ i = 3216 ∨ i = 3217 ∨ i = 3218 ∨ i = 3219 ∨ i = 3220 ∨ i = 3221 ∨ i = 3222 ∨ i = 3223 ∨ i = 3224 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3200, cov13_3201, cov13_3202, cov13_3203, cov13_3204, cov13_3205, cov13_3206, cov13_3207, cov13_3208, cov13_3209, cov13_3210, cov13_3211, cov13_3212, cov13_3213, cov13_3214, cov13_3215, cov13_3216, cov13_3217, cov13_3218, cov13_3219, cov13_3220, cov13_3221, cov13_3222, cov13_3223, cov13_3224]

end SymPlGH.Paper.Census
