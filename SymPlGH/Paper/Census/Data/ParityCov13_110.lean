module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2750 : 2750 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2750 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2751 : 2751 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2751 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2752 : 2752 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2752 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2753 : 2753 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2753 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2754 : 2754 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2754 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2755 : 2755 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2755 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2756 : 2756 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2756 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2757 : 2757 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2757 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2758 : 2758 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2758 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2759 : 2759 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2759 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2760 : 2760 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2760 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2761 : 2761 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2761 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2762 : 2762 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2762 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2763 : 2763 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2763 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2764 : 2764 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2764 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2765 : 2765 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2765 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2766 : 2766 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2766 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2767 : 2767 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2767 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2768 : 2768 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2768 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2769 : 2769 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2769 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2770 : 2770 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2770 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2771 : 2771 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2771 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2772 : 2772 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2772 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2773 : 2773 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2773 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2774 : 2774 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2774 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk110 : ∀ i ∈ List.range' 2750 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2750 ∨ i = 2751 ∨ i = 2752 ∨ i = 2753 ∨ i = 2754 ∨ i = 2755 ∨ i = 2756 ∨ i = 2757 ∨ i = 2758 ∨ i = 2759 ∨ i = 2760 ∨ i = 2761 ∨ i = 2762 ∨ i = 2763 ∨ i = 2764 ∨ i = 2765 ∨ i = 2766 ∨ i = 2767 ∨ i = 2768 ∨ i = 2769 ∨ i = 2770 ∨ i = 2771 ∨ i = 2772 ∨ i = 2773 ∨ i = 2774 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2750, cov13_2751, cov13_2752, cov13_2753, cov13_2754, cov13_2755, cov13_2756, cov13_2757, cov13_2758, cov13_2759, cov13_2760, cov13_2761, cov13_2762, cov13_2763, cov13_2764, cov13_2765, cov13_2766, cov13_2767, cov13_2768, cov13_2769, cov13_2770, cov13_2771, cov13_2772, cov13_2773, cov13_2774]

end SymPlGH.Paper.Census
