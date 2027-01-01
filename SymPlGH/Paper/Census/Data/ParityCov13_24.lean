module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_600 : 600 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 600 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_601 : 601 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 601 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_602 : 602 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 602 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_603 : 603 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 603 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_604 : 604 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 604 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_605 : 605 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 605 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_606 : 606 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 606 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_607 : 607 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 607 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_608 : 608 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 608 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_609 : 609 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 609 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_610 : 610 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 610 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_611 : 611 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 611 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_612 : 612 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 612 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_613 : 613 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 613 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_614 : 614 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 614 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_615 : 615 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 615 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 72 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_616 : 616 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 616 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_617 : 617 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 617 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_618 : 618 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 618 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_619 : 619 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 619 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_620 : 620 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 620 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_621 : 621 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 621 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_622 : 622 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 622 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_623 : 623 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 623 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_624 : 624 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 624 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk24 : ∀ i ∈ List.range' 600 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 600 ∨ i = 601 ∨ i = 602 ∨ i = 603 ∨ i = 604 ∨ i = 605 ∨ i = 606 ∨ i = 607 ∨ i = 608 ∨ i = 609 ∨ i = 610 ∨ i = 611 ∨ i = 612 ∨ i = 613 ∨ i = 614 ∨ i = 615 ∨ i = 616 ∨ i = 617 ∨ i = 618 ∨ i = 619 ∨ i = 620 ∨ i = 621 ∨ i = 622 ∨ i = 623 ∨ i = 624 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_600, cov13_601, cov13_602, cov13_603, cov13_604, cov13_605, cov13_606, cov13_607, cov13_608, cov13_609, cov13_610, cov13_611, cov13_612, cov13_613, cov13_614, cov13_615, cov13_616, cov13_617, cov13_618, cov13_619, cov13_620, cov13_621, cov13_622, cov13_623, cov13_624]

end SymPlGH.Paper.Census
