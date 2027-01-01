module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4225 : 4225 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4225 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4226 : 4226 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4226 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4227 : 4227 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4227 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4228 : 4228 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4228 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4229 : 4229 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4229 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4230 : 4230 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4230 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4231 : 4231 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4231 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4232 : 4232 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4232 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4233 : 4233 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4233 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4234 : 4234 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4234 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4235 : 4235 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4235 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 20 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4236 : 4236 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4236 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4237 : 4237 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4237 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4238 : 4238 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4238 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4239 : 4239 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4239 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4240 : 4240 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4240 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4241 : 4241 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4241 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4242 : 4242 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4242 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4243 : 4243 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4243 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4244 : 4244 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4244 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4245 : 4245 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4245 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4246 : 4246 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4246 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4247 : 4247 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4247 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4248 : 4248 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4248 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4249 : 4249 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4249 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk169 : ∀ i ∈ List.range' 4225 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4225 ∨ i = 4226 ∨ i = 4227 ∨ i = 4228 ∨ i = 4229 ∨ i = 4230 ∨ i = 4231 ∨ i = 4232 ∨ i = 4233 ∨ i = 4234 ∨ i = 4235 ∨ i = 4236 ∨ i = 4237 ∨ i = 4238 ∨ i = 4239 ∨ i = 4240 ∨ i = 4241 ∨ i = 4242 ∨ i = 4243 ∨ i = 4244 ∨ i = 4245 ∨ i = 4246 ∨ i = 4247 ∨ i = 4248 ∨ i = 4249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4225, cov13_4226, cov13_4227, cov13_4228, cov13_4229, cov13_4230, cov13_4231, cov13_4232, cov13_4233, cov13_4234, cov13_4235, cov13_4236, cov13_4237, cov13_4238, cov13_4239, cov13_4240, cov13_4241, cov13_4242, cov13_4243, cov13_4244, cov13_4245, cov13_4246, cov13_4247, cov13_4248, cov13_4249]

end SymPlGH.Paper.Census
