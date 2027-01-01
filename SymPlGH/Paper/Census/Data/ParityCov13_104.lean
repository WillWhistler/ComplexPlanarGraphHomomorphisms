module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2600 : 2600 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2600 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2601 : 2601 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2601 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2602 : 2602 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2602 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2603 : 2603 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2603 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2604 : 2604 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2604 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2605 : 2605 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2605 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2606 : 2606 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2606 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2607 : 2607 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2607 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2608 : 2608 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2608 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2609 : 2609 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2609 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2610 : 2610 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2610 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2611 : 2611 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2611 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2612 : 2612 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2612 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2613 : 2613 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2613 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2614 : 2614 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2614 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 140 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2615 : 2615 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2615 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2616 : 2616 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2616 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2617 : 2617 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2617 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2618 : 2618 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2618 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2619 : 2619 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2619 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2620 : 2620 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2620 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2621 : 2621 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2621 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2622 : 2622 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2622 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2623 : 2623 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2623 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2624 : 2624 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2624 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk104 : ∀ i ∈ List.range' 2600 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2600 ∨ i = 2601 ∨ i = 2602 ∨ i = 2603 ∨ i = 2604 ∨ i = 2605 ∨ i = 2606 ∨ i = 2607 ∨ i = 2608 ∨ i = 2609 ∨ i = 2610 ∨ i = 2611 ∨ i = 2612 ∨ i = 2613 ∨ i = 2614 ∨ i = 2615 ∨ i = 2616 ∨ i = 2617 ∨ i = 2618 ∨ i = 2619 ∨ i = 2620 ∨ i = 2621 ∨ i = 2622 ∨ i = 2623 ∨ i = 2624 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2600, cov13_2601, cov13_2602, cov13_2603, cov13_2604, cov13_2605, cov13_2606, cov13_2607, cov13_2608, cov13_2609, cov13_2610, cov13_2611, cov13_2612, cov13_2613, cov13_2614, cov13_2615, cov13_2616, cov13_2617, cov13_2618, cov13_2619, cov13_2620, cov13_2621, cov13_2622, cov13_2623, cov13_2624]

end SymPlGH.Paper.Census
