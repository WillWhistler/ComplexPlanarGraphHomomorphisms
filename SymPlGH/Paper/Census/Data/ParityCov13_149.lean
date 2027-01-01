module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3725 : 3725 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3725 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3726 : 3726 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3726 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3727 : 3727 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3727 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3728 : 3728 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3728 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3729 : 3729 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3729 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3730 : 3730 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3730 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3731 : 3731 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3731 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3732 : 3732 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3732 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3733 : 3733 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3733 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3734 : 3734 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3734 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3735 : 3735 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3735 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3736 : 3736 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3736 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3737 : 3737 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3737 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3738 : 3738 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3738 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3739 : 3739 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3739 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3740 : 3740 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3740 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3741 : 3741 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3741 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3742 : 3742 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3742 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3743 : 3743 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3743 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3744 : 3744 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3744 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3745 : 3745 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3745 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 217 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3746 : 3746 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3746 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3747 : 3747 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3747 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3748 : 3748 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3748 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3749 : 3749 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3749 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk149 : ∀ i ∈ List.range' 3725 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3725 ∨ i = 3726 ∨ i = 3727 ∨ i = 3728 ∨ i = 3729 ∨ i = 3730 ∨ i = 3731 ∨ i = 3732 ∨ i = 3733 ∨ i = 3734 ∨ i = 3735 ∨ i = 3736 ∨ i = 3737 ∨ i = 3738 ∨ i = 3739 ∨ i = 3740 ∨ i = 3741 ∨ i = 3742 ∨ i = 3743 ∨ i = 3744 ∨ i = 3745 ∨ i = 3746 ∨ i = 3747 ∨ i = 3748 ∨ i = 3749 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3725, cov13_3726, cov13_3727, cov13_3728, cov13_3729, cov13_3730, cov13_3731, cov13_3732, cov13_3733, cov13_3734, cov13_3735, cov13_3736, cov13_3737, cov13_3738, cov13_3739, cov13_3740, cov13_3741, cov13_3742, cov13_3743, cov13_3744, cov13_3745, cov13_3746, cov13_3747, cov13_3748, cov13_3749]

end SymPlGH.Paper.Census
