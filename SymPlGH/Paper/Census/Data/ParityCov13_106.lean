module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2650 : 2650 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2650 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2651 : 2651 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2651 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2652 : 2652 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2652 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2653 : 2653 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2653 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2654 : 2654 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2654 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2655 : 2655 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2655 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2656 : 2656 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2656 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2657 : 2657 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2657 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2658 : 2658 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2658 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2659 : 2659 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2659 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2660 : 2660 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2660 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 140 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2661 : 2661 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2661 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2662 : 2662 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2662 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2663 : 2663 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2663 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2664 : 2664 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2664 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2665 : 2665 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2665 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2666 : 2666 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2666 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2667 : 2667 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2667 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2668 : 2668 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2668 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2669 : 2669 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2669 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2670 : 2670 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2670 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2671 : 2671 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2671 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2672 : 2672 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2672 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2673 : 2673 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2673 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2674 : 2674 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2674 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk106 : ∀ i ∈ List.range' 2650 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2650 ∨ i = 2651 ∨ i = 2652 ∨ i = 2653 ∨ i = 2654 ∨ i = 2655 ∨ i = 2656 ∨ i = 2657 ∨ i = 2658 ∨ i = 2659 ∨ i = 2660 ∨ i = 2661 ∨ i = 2662 ∨ i = 2663 ∨ i = 2664 ∨ i = 2665 ∨ i = 2666 ∨ i = 2667 ∨ i = 2668 ∨ i = 2669 ∨ i = 2670 ∨ i = 2671 ∨ i = 2672 ∨ i = 2673 ∨ i = 2674 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2650, cov13_2651, cov13_2652, cov13_2653, cov13_2654, cov13_2655, cov13_2656, cov13_2657, cov13_2658, cov13_2659, cov13_2660, cov13_2661, cov13_2662, cov13_2663, cov13_2664, cov13_2665, cov13_2666, cov13_2667, cov13_2668, cov13_2669, cov13_2670, cov13_2671, cov13_2672, cov13_2673, cov13_2674]

end SymPlGH.Paper.Census
