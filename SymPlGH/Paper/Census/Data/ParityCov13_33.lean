module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_825 : 825 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 825 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_826 : 826 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 826 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_827 : 827 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 827 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_828 : 828 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 828 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_829 : 829 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 829 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_830 : 830 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 830 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_831 : 831 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 831 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_832 : 832 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 832 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_833 : 833 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 833 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_834 : 834 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 834 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_835 : 835 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 835 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_836 : 836 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 836 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_837 : 837 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 837 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_838 : 838 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 838 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_839 : 839 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 839 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_840 : 840 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 840 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_841 : 841 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 841 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_842 : 842 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 842 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_843 : 843 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 843 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_844 : 844 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 844 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_845 : 845 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 845 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_846 : 846 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 846 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_847 : 847 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 847 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_848 : 848 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 848 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_849 : 849 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 849 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk33 : ∀ i ∈ List.range' 825 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 825 ∨ i = 826 ∨ i = 827 ∨ i = 828 ∨ i = 829 ∨ i = 830 ∨ i = 831 ∨ i = 832 ∨ i = 833 ∨ i = 834 ∨ i = 835 ∨ i = 836 ∨ i = 837 ∨ i = 838 ∨ i = 839 ∨ i = 840 ∨ i = 841 ∨ i = 842 ∨ i = 843 ∨ i = 844 ∨ i = 845 ∨ i = 846 ∨ i = 847 ∨ i = 848 ∨ i = 849 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_825, cov13_826, cov13_827, cov13_828, cov13_829, cov13_830, cov13_831, cov13_832, cov13_833, cov13_834, cov13_835, cov13_836, cov13_837, cov13_838, cov13_839, cov13_840, cov13_841, cov13_842, cov13_843, cov13_844, cov13_845, cov13_846, cov13_847, cov13_848, cov13_849]

end SymPlGH.Paper.Census
