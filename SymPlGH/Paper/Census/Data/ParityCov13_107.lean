module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2675 : 2675 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2675 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2676 : 2676 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2676 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2677 : 2677 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2677 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2678 : 2678 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2678 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2679 : 2679 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2679 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2680 : 2680 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2680 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2681 : 2681 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2681 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2682 : 2682 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2682 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2683 : 2683 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2683 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2684 : 2684 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2684 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2685 : 2685 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2685 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2686 : 2686 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2686 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2687 : 2687 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2687 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2688 : 2688 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2688 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2689 : 2689 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2689 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2690 : 2690 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2690 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2691 : 2691 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2691 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2692 : 2692 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2692 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2693 : 2693 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2693 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2694 : 2694 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2694 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2695 : 2695 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2695 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2696 : 2696 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2696 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2697 : 2697 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2697 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2698 : 2698 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2698 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2699 : 2699 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2699 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk107 : ∀ i ∈ List.range' 2675 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2675 ∨ i = 2676 ∨ i = 2677 ∨ i = 2678 ∨ i = 2679 ∨ i = 2680 ∨ i = 2681 ∨ i = 2682 ∨ i = 2683 ∨ i = 2684 ∨ i = 2685 ∨ i = 2686 ∨ i = 2687 ∨ i = 2688 ∨ i = 2689 ∨ i = 2690 ∨ i = 2691 ∨ i = 2692 ∨ i = 2693 ∨ i = 2694 ∨ i = 2695 ∨ i = 2696 ∨ i = 2697 ∨ i = 2698 ∨ i = 2699 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2675, cov13_2676, cov13_2677, cov13_2678, cov13_2679, cov13_2680, cov13_2681, cov13_2682, cov13_2683, cov13_2684, cov13_2685, cov13_2686, cov13_2687, cov13_2688, cov13_2689, cov13_2690, cov13_2691, cov13_2692, cov13_2693, cov13_2694, cov13_2695, cov13_2696, cov13_2697, cov13_2698, cov13_2699]

end SymPlGH.Paper.Census
