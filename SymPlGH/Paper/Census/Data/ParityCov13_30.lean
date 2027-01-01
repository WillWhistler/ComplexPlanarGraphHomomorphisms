module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_750 : 750 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 750 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_751 : 751 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 751 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_752 : 752 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 752 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_753 : 753 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 753 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_754 : 754 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 754 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_755 : 755 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 755 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_756 : 756 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 756 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_757 : 757 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 757 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_758 : 758 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 758 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_759 : 759 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 759 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_760 : 760 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 760 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_761 : 761 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 761 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_762 : 762 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 762 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_763 : 763 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 763 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_764 : 764 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 764 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_765 : 765 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 765 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_766 : 766 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 766 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_767 : 767 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 767 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_768 : 768 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 768 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_769 : 769 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 769 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_770 : 770 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 770 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_771 : 771 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 771 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_772 : 772 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 772 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_773 : 773 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 773 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_774 : 774 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 774 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk30 : ∀ i ∈ List.range' 750 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 750 ∨ i = 751 ∨ i = 752 ∨ i = 753 ∨ i = 754 ∨ i = 755 ∨ i = 756 ∨ i = 757 ∨ i = 758 ∨ i = 759 ∨ i = 760 ∨ i = 761 ∨ i = 762 ∨ i = 763 ∨ i = 764 ∨ i = 765 ∨ i = 766 ∨ i = 767 ∨ i = 768 ∨ i = 769 ∨ i = 770 ∨ i = 771 ∨ i = 772 ∨ i = 773 ∨ i = 774 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_750, cov13_751, cov13_752, cov13_753, cov13_754, cov13_755, cov13_756, cov13_757, cov13_758, cov13_759, cov13_760, cov13_761, cov13_762, cov13_763, cov13_764, cov13_765, cov13_766, cov13_767, cov13_768, cov13_769, cov13_770, cov13_771, cov13_772, cov13_773, cov13_774]

end SymPlGH.Paper.Census
