module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3700 : 3700 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3700 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3701 : 3701 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3701 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3702 : 3702 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3702 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3703 : 3703 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3703 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3704 : 3704 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3704 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3705 : 3705 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3705 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3706 : 3706 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3706 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3707 : 3707 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3707 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3708 : 3708 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3708 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3709 : 3709 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3709 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3710 : 3710 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3710 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3711 : 3711 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3711 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3712 : 3712 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3712 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3713 : 3713 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3713 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3714 : 3714 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3714 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3715 : 3715 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3715 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3716 : 3716 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3716 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3717 : 3717 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3717 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3718 : 3718 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3718 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3719 : 3719 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3719 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3720 : 3720 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3720 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3721 : 3721 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3721 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3722 : 3722 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3722 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3723 : 3723 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3723 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3724 : 3724 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3724 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk148 : ∀ i ∈ List.range' 3700 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3700 ∨ i = 3701 ∨ i = 3702 ∨ i = 3703 ∨ i = 3704 ∨ i = 3705 ∨ i = 3706 ∨ i = 3707 ∨ i = 3708 ∨ i = 3709 ∨ i = 3710 ∨ i = 3711 ∨ i = 3712 ∨ i = 3713 ∨ i = 3714 ∨ i = 3715 ∨ i = 3716 ∨ i = 3717 ∨ i = 3718 ∨ i = 3719 ∨ i = 3720 ∨ i = 3721 ∨ i = 3722 ∨ i = 3723 ∨ i = 3724 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3700, cov13_3701, cov13_3702, cov13_3703, cov13_3704, cov13_3705, cov13_3706, cov13_3707, cov13_3708, cov13_3709, cov13_3710, cov13_3711, cov13_3712, cov13_3713, cov13_3714, cov13_3715, cov13_3716, cov13_3717, cov13_3718, cov13_3719, cov13_3720, cov13_3721, cov13_3722, cov13_3723, cov13_3724]

end SymPlGH.Paper.Census
