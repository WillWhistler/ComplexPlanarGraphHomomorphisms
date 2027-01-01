module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2575 : 2575 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2575 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2576 : 2576 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2576 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2577 : 2577 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2577 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2578 : 2578 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2578 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2579 : 2579 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2579 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2580 : 2580 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2580 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2581 : 2581 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2581 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2582 : 2582 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2582 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2583 : 2583 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2583 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2584 : 2584 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2584 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2585 : 2585 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2585 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2586 : 2586 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2586 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2587 : 2587 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2587 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2588 : 2588 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2588 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2589 : 2589 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2589 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2590 : 2590 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2590 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2591 : 2591 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2591 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2592 : 2592 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2592 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 72 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2593 : 2593 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2593 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2594 : 2594 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2594 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2595 : 2595 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2595 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2596 : 2596 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2596 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2597 : 2597 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2597 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2598 : 2598 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2598 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2599 : 2599 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2599 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk103 : ∀ i ∈ List.range' 2575 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2575 ∨ i = 2576 ∨ i = 2577 ∨ i = 2578 ∨ i = 2579 ∨ i = 2580 ∨ i = 2581 ∨ i = 2582 ∨ i = 2583 ∨ i = 2584 ∨ i = 2585 ∨ i = 2586 ∨ i = 2587 ∨ i = 2588 ∨ i = 2589 ∨ i = 2590 ∨ i = 2591 ∨ i = 2592 ∨ i = 2593 ∨ i = 2594 ∨ i = 2595 ∨ i = 2596 ∨ i = 2597 ∨ i = 2598 ∨ i = 2599 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2575, cov13_2576, cov13_2577, cov13_2578, cov13_2579, cov13_2580, cov13_2581, cov13_2582, cov13_2583, cov13_2584, cov13_2585, cov13_2586, cov13_2587, cov13_2588, cov13_2589, cov13_2590, cov13_2591, cov13_2592, cov13_2593, cov13_2594, cov13_2595, cov13_2596, cov13_2597, cov13_2598, cov13_2599]

end SymPlGH.Paper.Census
