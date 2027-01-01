module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_425 : 425 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 425 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 105 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_426 : 426 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 426 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_427 : 427 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 427 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_428 : 428 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 428 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_429 : 429 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 429 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_430 : 430 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 430 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_431 : 431 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 431 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_432 : 432 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 432 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_433 : 433 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 433 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_434 : 434 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 434 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_435 : 435 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 435 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_436 : 436 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 436 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_437 : 437 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 437 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_438 : 438 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 438 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 33 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_439 : 439 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 439 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_440 : 440 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 440 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_441 : 441 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 441 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_442 : 442 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 442 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_443 : 443 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 443 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_444 : 444 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 444 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_445 : 445 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 445 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_446 : 446 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 446 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_447 : 447 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 447 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_448 : 448 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 448 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 179 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_449 : 449 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 449 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk17 : ∀ i ∈ List.range' 425 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 425 ∨ i = 426 ∨ i = 427 ∨ i = 428 ∨ i = 429 ∨ i = 430 ∨ i = 431 ∨ i = 432 ∨ i = 433 ∨ i = 434 ∨ i = 435 ∨ i = 436 ∨ i = 437 ∨ i = 438 ∨ i = 439 ∨ i = 440 ∨ i = 441 ∨ i = 442 ∨ i = 443 ∨ i = 444 ∨ i = 445 ∨ i = 446 ∨ i = 447 ∨ i = 448 ∨ i = 449 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_425, cov13_426, cov13_427, cov13_428, cov13_429, cov13_430, cov13_431, cov13_432, cov13_433, cov13_434, cov13_435, cov13_436, cov13_437, cov13_438, cov13_439, cov13_440, cov13_441, cov13_442, cov13_443, cov13_444, cov13_445, cov13_446, cov13_447, cov13_448, cov13_449]

end SymPlGH.Paper.Census
