module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2525 : 2525 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2525 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2526 : 2526 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2526 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2527 : 2527 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2527 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2528 : 2528 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2528 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2529 : 2529 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2529 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2530 : 2530 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2530 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2531 : 2531 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2531 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2532 : 2532 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2532 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2533 : 2533 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2533 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2534 : 2534 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2534 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2535 : 2535 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2535 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2536 : 2536 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2536 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2537 : 2537 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2537 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2538 : 2538 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2538 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2539 : 2539 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2539 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2540 : 2540 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2540 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2541 : 2541 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2541 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2542 : 2542 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2542 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2543 : 2543 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2543 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2544 : 2544 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2544 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2545 : 2545 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2545 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2546 : 2546 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2546 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2547 : 2547 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2547 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2548 : 2548 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2548 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 178 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2549 : 2549 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2549 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk101 : ∀ i ∈ List.range' 2525 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2525 ∨ i = 2526 ∨ i = 2527 ∨ i = 2528 ∨ i = 2529 ∨ i = 2530 ∨ i = 2531 ∨ i = 2532 ∨ i = 2533 ∨ i = 2534 ∨ i = 2535 ∨ i = 2536 ∨ i = 2537 ∨ i = 2538 ∨ i = 2539 ∨ i = 2540 ∨ i = 2541 ∨ i = 2542 ∨ i = 2543 ∨ i = 2544 ∨ i = 2545 ∨ i = 2546 ∨ i = 2547 ∨ i = 2548 ∨ i = 2549 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2525, cov13_2526, cov13_2527, cov13_2528, cov13_2529, cov13_2530, cov13_2531, cov13_2532, cov13_2533, cov13_2534, cov13_2535, cov13_2536, cov13_2537, cov13_2538, cov13_2539, cov13_2540, cov13_2541, cov13_2542, cov13_2543, cov13_2544, cov13_2545, cov13_2546, cov13_2547, cov13_2548, cov13_2549]

end SymPlGH.Paper.Census
