module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2725 : 2725 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2725 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2726 : 2726 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2726 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2727 : 2727 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2727 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2728 : 2728 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2728 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2729 : 2729 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2729 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2730 : 2730 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2730 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2731 : 2731 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2731 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2732 : 2732 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2732 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2733 : 2733 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2733 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2734 : 2734 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2734 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2735 : 2735 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2735 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2736 : 2736 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2736 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2737 : 2737 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2737 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2738 : 2738 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2738 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2739 : 2739 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2739 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2740 : 2740 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2740 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2741 : 2741 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2741 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2742 : 2742 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2742 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2743 : 2743 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2743 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 65 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2744 : 2744 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2744 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2745 : 2745 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2745 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2746 : 2746 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2746 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2747 : 2747 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2747 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2748 : 2748 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2748 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 32 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2749 : 2749 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2749 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 29 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk109 : ∀ i ∈ List.range' 2725 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2725 ∨ i = 2726 ∨ i = 2727 ∨ i = 2728 ∨ i = 2729 ∨ i = 2730 ∨ i = 2731 ∨ i = 2732 ∨ i = 2733 ∨ i = 2734 ∨ i = 2735 ∨ i = 2736 ∨ i = 2737 ∨ i = 2738 ∨ i = 2739 ∨ i = 2740 ∨ i = 2741 ∨ i = 2742 ∨ i = 2743 ∨ i = 2744 ∨ i = 2745 ∨ i = 2746 ∨ i = 2747 ∨ i = 2748 ∨ i = 2749 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2725, cov13_2726, cov13_2727, cov13_2728, cov13_2729, cov13_2730, cov13_2731, cov13_2732, cov13_2733, cov13_2734, cov13_2735, cov13_2736, cov13_2737, cov13_2738, cov13_2739, cov13_2740, cov13_2741, cov13_2742, cov13_2743, cov13_2744, cov13_2745, cov13_2746, cov13_2747, cov13_2748, cov13_2749]

end SymPlGH.Paper.Census
