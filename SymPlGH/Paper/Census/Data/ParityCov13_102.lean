module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2550 : 2550 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2550 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2551 : 2551 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2551 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2552 : 2552 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2552 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2553 : 2553 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2553 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2554 : 2554 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2554 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2555 : 2555 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2555 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2556 : 2556 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2556 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2557 : 2557 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2557 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2558 : 2558 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2558 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2559 : 2559 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2559 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2560 : 2560 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2560 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2561 : 2561 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2561 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2562 : 2562 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2562 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2563 : 2563 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2563 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2564 : 2564 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2564 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2565 : 2565 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2565 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2566 : 2566 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2566 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2567 : 2567 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2567 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2568 : 2568 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2568 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2569 : 2569 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2569 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 178 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2570 : 2570 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2570 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2571 : 2571 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2571 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2572 : 2572 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2572 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2573 : 2573 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2573 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2574 : 2574 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2574 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk102 : ∀ i ∈ List.range' 2550 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2550 ∨ i = 2551 ∨ i = 2552 ∨ i = 2553 ∨ i = 2554 ∨ i = 2555 ∨ i = 2556 ∨ i = 2557 ∨ i = 2558 ∨ i = 2559 ∨ i = 2560 ∨ i = 2561 ∨ i = 2562 ∨ i = 2563 ∨ i = 2564 ∨ i = 2565 ∨ i = 2566 ∨ i = 2567 ∨ i = 2568 ∨ i = 2569 ∨ i = 2570 ∨ i = 2571 ∨ i = 2572 ∨ i = 2573 ∨ i = 2574 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2550, cov13_2551, cov13_2552, cov13_2553, cov13_2554, cov13_2555, cov13_2556, cov13_2557, cov13_2558, cov13_2559, cov13_2560, cov13_2561, cov13_2562, cov13_2563, cov13_2564, cov13_2565, cov13_2566, cov13_2567, cov13_2568, cov13_2569, cov13_2570, cov13_2571, cov13_2572, cov13_2573, cov13_2574]

end SymPlGH.Paper.Census
