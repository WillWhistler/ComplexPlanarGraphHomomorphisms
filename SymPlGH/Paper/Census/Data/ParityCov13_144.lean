module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3600 : 3600 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3600 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3601 : 3601 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3601 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3602 : 3602 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3602 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3603 : 3603 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3603 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3604 : 3604 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3604 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3605 : 3605 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3605 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3606 : 3606 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3606 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3607 : 3607 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3607 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 138 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3608 : 3608 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3608 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3609 : 3609 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3609 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3610 : 3610 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3610 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 32 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3611 : 3611 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3611 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3612 : 3612 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3612 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3613 : 3613 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3613 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3614 : 3614 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3614 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3615 : 3615 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3615 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3616 : 3616 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3616 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3617 : 3617 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3617 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3618 : 3618 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3618 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 179 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3619 : 3619 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3619 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3620 : 3620 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3620 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3621 : 3621 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3621 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3622 : 3622 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3622 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3623 : 3623 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3623 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3624 : 3624 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3624 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk144 : ∀ i ∈ List.range' 3600 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3600 ∨ i = 3601 ∨ i = 3602 ∨ i = 3603 ∨ i = 3604 ∨ i = 3605 ∨ i = 3606 ∨ i = 3607 ∨ i = 3608 ∨ i = 3609 ∨ i = 3610 ∨ i = 3611 ∨ i = 3612 ∨ i = 3613 ∨ i = 3614 ∨ i = 3615 ∨ i = 3616 ∨ i = 3617 ∨ i = 3618 ∨ i = 3619 ∨ i = 3620 ∨ i = 3621 ∨ i = 3622 ∨ i = 3623 ∨ i = 3624 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3600, cov13_3601, cov13_3602, cov13_3603, cov13_3604, cov13_3605, cov13_3606, cov13_3607, cov13_3608, cov13_3609, cov13_3610, cov13_3611, cov13_3612, cov13_3613, cov13_3614, cov13_3615, cov13_3616, cov13_3617, cov13_3618, cov13_3619, cov13_3620, cov13_3621, cov13_3622, cov13_3623, cov13_3624]

end SymPlGH.Paper.Census
