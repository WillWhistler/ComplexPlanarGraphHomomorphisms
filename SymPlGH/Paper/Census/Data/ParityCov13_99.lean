module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2475 : 2475 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2475 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2476 : 2476 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2476 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2477 : 2477 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2477 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2478 : 2478 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2478 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2479 : 2479 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2479 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2480 : 2480 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2480 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2481 : 2481 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2481 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2482 : 2482 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2482 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2483 : 2483 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2483 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2484 : 2484 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2484 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2485 : 2485 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2485 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2486 : 2486 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2486 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2487 : 2487 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2487 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2488 : 2488 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2488 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2489 : 2489 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2489 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2490 : 2490 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2490 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2491 : 2491 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2491 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2492 : 2492 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2492 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2493 : 2493 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2493 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2494 : 2494 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2494 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2495 : 2495 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2495 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2496 : 2496 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2496 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2497 : 2497 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2497 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2498 : 2498 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2498 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2499 : 2499 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2499 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk99 : ∀ i ∈ List.range' 2475 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2475 ∨ i = 2476 ∨ i = 2477 ∨ i = 2478 ∨ i = 2479 ∨ i = 2480 ∨ i = 2481 ∨ i = 2482 ∨ i = 2483 ∨ i = 2484 ∨ i = 2485 ∨ i = 2486 ∨ i = 2487 ∨ i = 2488 ∨ i = 2489 ∨ i = 2490 ∨ i = 2491 ∨ i = 2492 ∨ i = 2493 ∨ i = 2494 ∨ i = 2495 ∨ i = 2496 ∨ i = 2497 ∨ i = 2498 ∨ i = 2499 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2475, cov13_2476, cov13_2477, cov13_2478, cov13_2479, cov13_2480, cov13_2481, cov13_2482, cov13_2483, cov13_2484, cov13_2485, cov13_2486, cov13_2487, cov13_2488, cov13_2489, cov13_2490, cov13_2491, cov13_2492, cov13_2493, cov13_2494, cov13_2495, cov13_2496, cov13_2497, cov13_2498, cov13_2499]

end SymPlGH.Paper.Census
