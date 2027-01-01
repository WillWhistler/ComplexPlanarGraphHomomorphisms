module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3800 : 3800 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3800 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3801 : 3801 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3801 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3802 : 3802 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3802 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3803 : 3803 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3803 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3804 : 3804 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3804 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 71 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3805 : 3805 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3805 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3806 : 3806 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3806 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3807 : 3807 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3807 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3808 : 3808 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3808 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3809 : 3809 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3809 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3810 : 3810 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3810 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3811 : 3811 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3811 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3812 : 3812 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3812 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3813 : 3813 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3813 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3814 : 3814 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3814 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3815 : 3815 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3815 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3816 : 3816 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3816 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3817 : 3817 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3817 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3818 : 3818 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3818 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3819 : 3819 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3819 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3820 : 3820 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3820 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 72 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3821 : 3821 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3821 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3822 : 3822 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3822 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3823 : 3823 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3823 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3824 : 3824 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3824 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk152 : ∀ i ∈ List.range' 3800 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3800 ∨ i = 3801 ∨ i = 3802 ∨ i = 3803 ∨ i = 3804 ∨ i = 3805 ∨ i = 3806 ∨ i = 3807 ∨ i = 3808 ∨ i = 3809 ∨ i = 3810 ∨ i = 3811 ∨ i = 3812 ∨ i = 3813 ∨ i = 3814 ∨ i = 3815 ∨ i = 3816 ∨ i = 3817 ∨ i = 3818 ∨ i = 3819 ∨ i = 3820 ∨ i = 3821 ∨ i = 3822 ∨ i = 3823 ∨ i = 3824 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3800, cov13_3801, cov13_3802, cov13_3803, cov13_3804, cov13_3805, cov13_3806, cov13_3807, cov13_3808, cov13_3809, cov13_3810, cov13_3811, cov13_3812, cov13_3813, cov13_3814, cov13_3815, cov13_3816, cov13_3817, cov13_3818, cov13_3819, cov13_3820, cov13_3821, cov13_3822, cov13_3823, cov13_3824]

end SymPlGH.Paper.Census
