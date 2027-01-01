module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_450 : 450 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 450 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_451 : 451 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 451 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_452 : 452 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 452 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_453 : 453 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 453 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_454 : 454 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 454 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_455 : 455 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 455 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_456 : 456 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 456 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_457 : 457 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 457 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_458 : 458 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 458 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_459 : 459 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 459 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_460 : 460 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 460 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 29 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_461 : 461 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 461 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_462 : 462 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 462 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_463 : 463 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 463 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_464 : 464 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 464 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_465 : 465 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 465 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_466 : 466 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 466 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_467 : 467 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 467 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_468 : 468 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 468 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_469 : 469 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 469 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_470 : 470 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 470 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_471 : 471 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 471 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_472 : 472 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 472 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_473 : 473 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 473 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_474 : 474 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 474 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk18 : ∀ i ∈ List.range' 450 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 450 ∨ i = 451 ∨ i = 452 ∨ i = 453 ∨ i = 454 ∨ i = 455 ∨ i = 456 ∨ i = 457 ∨ i = 458 ∨ i = 459 ∨ i = 460 ∨ i = 461 ∨ i = 462 ∨ i = 463 ∨ i = 464 ∨ i = 465 ∨ i = 466 ∨ i = 467 ∨ i = 468 ∨ i = 469 ∨ i = 470 ∨ i = 471 ∨ i = 472 ∨ i = 473 ∨ i = 474 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_450, cov13_451, cov13_452, cov13_453, cov13_454, cov13_455, cov13_456, cov13_457, cov13_458, cov13_459, cov13_460, cov13_461, cov13_462, cov13_463, cov13_464, cov13_465, cov13_466, cov13_467, cov13_468, cov13_469, cov13_470, cov13_471, cov13_472, cov13_473, cov13_474]

end SymPlGH.Paper.Census
