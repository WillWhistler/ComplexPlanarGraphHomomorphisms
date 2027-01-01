module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_375 : 375 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 375 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_376 : 376 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 376 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_377 : 377 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 377 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_378 : 378 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 378 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_379 : 379 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 379 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_380 : 380 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 380 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_381 : 381 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 381 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_382 : 382 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 382 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_383 : 383 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 383 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_384 : 384 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 384 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 140 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_385 : 385 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 385 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_386 : 386 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 386 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_387 : 387 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 387 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_388 : 388 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 388 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_389 : 389 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 389 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_390 : 390 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 390 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_391 : 391 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 391 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_392 : 392 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 392 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 210 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_393 : 393 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 393 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_394 : 394 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 394 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_395 : 395 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 395 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_396 : 396 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 396 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_397 : 397 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 397 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_398 : 398 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 398 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_399 : 399 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 399 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk15 : ∀ i ∈ List.range' 375 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 375 ∨ i = 376 ∨ i = 377 ∨ i = 378 ∨ i = 379 ∨ i = 380 ∨ i = 381 ∨ i = 382 ∨ i = 383 ∨ i = 384 ∨ i = 385 ∨ i = 386 ∨ i = 387 ∨ i = 388 ∨ i = 389 ∨ i = 390 ∨ i = 391 ∨ i = 392 ∨ i = 393 ∨ i = 394 ∨ i = 395 ∨ i = 396 ∨ i = 397 ∨ i = 398 ∨ i = 399 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_375, cov13_376, cov13_377, cov13_378, cov13_379, cov13_380, cov13_381, cov13_382, cov13_383, cov13_384, cov13_385, cov13_386, cov13_387, cov13_388, cov13_389, cov13_390, cov13_391, cov13_392, cov13_393, cov13_394, cov13_395, cov13_396, cov13_397, cov13_398, cov13_399]

end SymPlGH.Paper.Census
