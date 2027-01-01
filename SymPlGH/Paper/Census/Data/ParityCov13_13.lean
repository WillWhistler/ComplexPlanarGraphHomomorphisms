module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_325 : 325 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 325 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_326 : 326 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 326 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_327 : 327 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 327 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_328 : 328 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 328 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_329 : 329 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 329 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_330 : 330 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 330 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_331 : 331 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 331 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_332 : 332 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 332 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_333 : 333 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 333 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 138 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_334 : 334 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 334 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_335 : 335 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 335 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_336 : 336 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 336 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 65 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_337 : 337 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 337 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_338 : 338 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 338 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_339 : 339 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 339 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_340 : 340 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 340 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_341 : 341 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 341 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_342 : 342 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 342 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_343 : 343 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 343 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_344 : 344 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 344 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_345 : 345 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 345 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 71 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_346 : 346 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 346 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_347 : 347 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 347 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_348 : 348 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 348 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_349 : 349 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 349 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk13 : ∀ i ∈ List.range' 325 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 325 ∨ i = 326 ∨ i = 327 ∨ i = 328 ∨ i = 329 ∨ i = 330 ∨ i = 331 ∨ i = 332 ∨ i = 333 ∨ i = 334 ∨ i = 335 ∨ i = 336 ∨ i = 337 ∨ i = 338 ∨ i = 339 ∨ i = 340 ∨ i = 341 ∨ i = 342 ∨ i = 343 ∨ i = 344 ∨ i = 345 ∨ i = 346 ∨ i = 347 ∨ i = 348 ∨ i = 349 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_325, cov13_326, cov13_327, cov13_328, cov13_329, cov13_330, cov13_331, cov13_332, cov13_333, cov13_334, cov13_335, cov13_336, cov13_337, cov13_338, cov13_339, cov13_340, cov13_341, cov13_342, cov13_343, cov13_344, cov13_345, cov13_346, cov13_347, cov13_348, cov13_349]

end SymPlGH.Paper.Census
