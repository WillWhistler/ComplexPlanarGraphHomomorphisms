module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_350 : 350 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 350 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_351 : 351 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 351 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_352 : 352 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 352 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_353 : 353 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 353 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_354 : 354 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 354 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_355 : 355 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 355 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_356 : 356 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 356 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_357 : 357 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 357 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_358 : 358 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 358 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_359 : 359 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 359 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_360 : 360 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 360 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_361 : 361 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 361 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_362 : 362 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 362 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_363 : 363 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 363 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_364 : 364 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 364 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_365 : 365 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 365 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_366 : 366 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 366 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_367 : 367 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 367 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_368 : 368 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 368 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_369 : 369 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 369 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_370 : 370 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 370 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_371 : 371 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 371 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_372 : 372 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 372 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_373 : 373 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 373 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_374 : 374 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 374 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk14 : ∀ i ∈ List.range' 350 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 350 ∨ i = 351 ∨ i = 352 ∨ i = 353 ∨ i = 354 ∨ i = 355 ∨ i = 356 ∨ i = 357 ∨ i = 358 ∨ i = 359 ∨ i = 360 ∨ i = 361 ∨ i = 362 ∨ i = 363 ∨ i = 364 ∨ i = 365 ∨ i = 366 ∨ i = 367 ∨ i = 368 ∨ i = 369 ∨ i = 370 ∨ i = 371 ∨ i = 372 ∨ i = 373 ∨ i = 374 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_350, cov13_351, cov13_352, cov13_353, cov13_354, cov13_355, cov13_356, cov13_357, cov13_358, cov13_359, cov13_360, cov13_361, cov13_362, cov13_363, cov13_364, cov13_365, cov13_366, cov13_367, cov13_368, cov13_369, cov13_370, cov13_371, cov13_372, cov13_373, cov13_374]

end SymPlGH.Paper.Census
