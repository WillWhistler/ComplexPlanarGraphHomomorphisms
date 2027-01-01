module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2775 : 2775 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2775 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2776 : 2776 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2776 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2777 : 2777 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2777 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2778 : 2778 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2778 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 25 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2779 : 2779 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2779 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2780 : 2780 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2780 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2781 : 2781 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2781 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2782 : 2782 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2782 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2783 : 2783 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2783 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2784 : 2784 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2784 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2785 : 2785 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2785 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2786 : 2786 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2786 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2787 : 2787 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2787 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2788 : 2788 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2788 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2789 : 2789 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2789 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2790 : 2790 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2790 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2791 : 2791 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2791 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2792 : 2792 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2792 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2793 : 2793 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2793 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2794 : 2794 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2794 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2795 : 2795 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2795 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2796 : 2796 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2796 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2797 : 2797 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2797 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2798 : 2798 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2798 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2799 : 2799 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2799 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk111 : ∀ i ∈ List.range' 2775 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2775 ∨ i = 2776 ∨ i = 2777 ∨ i = 2778 ∨ i = 2779 ∨ i = 2780 ∨ i = 2781 ∨ i = 2782 ∨ i = 2783 ∨ i = 2784 ∨ i = 2785 ∨ i = 2786 ∨ i = 2787 ∨ i = 2788 ∨ i = 2789 ∨ i = 2790 ∨ i = 2791 ∨ i = 2792 ∨ i = 2793 ∨ i = 2794 ∨ i = 2795 ∨ i = 2796 ∨ i = 2797 ∨ i = 2798 ∨ i = 2799 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2775, cov13_2776, cov13_2777, cov13_2778, cov13_2779, cov13_2780, cov13_2781, cov13_2782, cov13_2783, cov13_2784, cov13_2785, cov13_2786, cov13_2787, cov13_2788, cov13_2789, cov13_2790, cov13_2791, cov13_2792, cov13_2793, cov13_2794, cov13_2795, cov13_2796, cov13_2797, cov13_2798, cov13_2799]

end SymPlGH.Paper.Census
