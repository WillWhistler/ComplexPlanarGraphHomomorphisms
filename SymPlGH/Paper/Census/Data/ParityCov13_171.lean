module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4275 : 4275 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4275 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4276 : 4276 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4276 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4277 : 4277 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4277 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4278 : 4278 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4278 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4279 : 4279 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4279 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4280 : 4280 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4280 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4281 : 4281 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4281 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4282 : 4282 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4282 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4283 : 4283 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4283 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4284 : 4284 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4284 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4285 : 4285 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4285 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4286 : 4286 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4286 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4287 : 4287 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4287 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4288 : 4288 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4288 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4289 : 4289 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4289 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4290 : 4290 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4290 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4291 : 4291 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4291 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4292 : 4292 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4292 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4293 : 4293 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4293 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4294 : 4294 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4294 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4295 : 4295 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4295 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4296 : 4296 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4296 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4297 : 4297 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4297 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4298 : 4298 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4298 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4299 : 4299 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4299 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk171 : ∀ i ∈ List.range' 4275 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4275 ∨ i = 4276 ∨ i = 4277 ∨ i = 4278 ∨ i = 4279 ∨ i = 4280 ∨ i = 4281 ∨ i = 4282 ∨ i = 4283 ∨ i = 4284 ∨ i = 4285 ∨ i = 4286 ∨ i = 4287 ∨ i = 4288 ∨ i = 4289 ∨ i = 4290 ∨ i = 4291 ∨ i = 4292 ∨ i = 4293 ∨ i = 4294 ∨ i = 4295 ∨ i = 4296 ∨ i = 4297 ∨ i = 4298 ∨ i = 4299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4275, cov13_4276, cov13_4277, cov13_4278, cov13_4279, cov13_4280, cov13_4281, cov13_4282, cov13_4283, cov13_4284, cov13_4285, cov13_4286, cov13_4287, cov13_4288, cov13_4289, cov13_4290, cov13_4291, cov13_4292, cov13_4293, cov13_4294, cov13_4295, cov13_4296, cov13_4297, cov13_4298, cov13_4299]

end SymPlGH.Paper.Census
