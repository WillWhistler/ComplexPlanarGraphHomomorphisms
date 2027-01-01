module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4200 : 4200 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4200 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4201 : 4201 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4201 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4202 : 4202 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4202 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4203 : 4203 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4203 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4204 : 4204 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4204 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4205 : 4205 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4205 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4206 : 4206 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4206 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4207 : 4207 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4207 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4208 : 4208 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4208 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4209 : 4209 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4209 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4210 : 4210 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4210 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4211 : 4211 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4211 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4212 : 4212 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4212 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4213 : 4213 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4213 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4214 : 4214 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4214 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 32 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4215 : 4215 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4215 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4216 : 4216 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4216 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4217 : 4217 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4217 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4218 : 4218 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4218 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4219 : 4219 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4219 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4220 : 4220 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4220 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4221 : 4221 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4221 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4222 : 4222 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4222 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4223 : 4223 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4223 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4224 : 4224 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4224 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk168 : ∀ i ∈ List.range' 4200 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4200 ∨ i = 4201 ∨ i = 4202 ∨ i = 4203 ∨ i = 4204 ∨ i = 4205 ∨ i = 4206 ∨ i = 4207 ∨ i = 4208 ∨ i = 4209 ∨ i = 4210 ∨ i = 4211 ∨ i = 4212 ∨ i = 4213 ∨ i = 4214 ∨ i = 4215 ∨ i = 4216 ∨ i = 4217 ∨ i = 4218 ∨ i = 4219 ∨ i = 4220 ∨ i = 4221 ∨ i = 4222 ∨ i = 4223 ∨ i = 4224 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4200, cov13_4201, cov13_4202, cov13_4203, cov13_4204, cov13_4205, cov13_4206, cov13_4207, cov13_4208, cov13_4209, cov13_4210, cov13_4211, cov13_4212, cov13_4213, cov13_4214, cov13_4215, cov13_4216, cov13_4217, cov13_4218, cov13_4219, cov13_4220, cov13_4221, cov13_4222, cov13_4223, cov13_4224]

end SymPlGH.Paper.Census
