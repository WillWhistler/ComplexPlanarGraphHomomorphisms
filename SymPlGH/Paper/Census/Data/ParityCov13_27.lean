module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_675 : 675 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 675 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_676 : 676 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 676 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_677 : 677 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 677 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_678 : 678 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 678 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_679 : 679 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 679 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_680 : 680 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 680 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_681 : 681 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 681 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_682 : 682 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 682 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_683 : 683 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 683 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_684 : 684 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 684 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_685 : 685 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 685 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_686 : 686 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 686 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_687 : 687 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 687 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_688 : 688 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 688 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_689 : 689 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 689 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_690 : 690 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 690 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_691 : 691 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 691 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 71 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_692 : 692 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 692 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_693 : 693 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 693 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_694 : 694 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 694 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_695 : 695 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 695 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_696 : 696 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 696 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_697 : 697 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 697 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_698 : 698 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 698 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_699 : 699 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 699 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk27 : ∀ i ∈ List.range' 675 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 675 ∨ i = 676 ∨ i = 677 ∨ i = 678 ∨ i = 679 ∨ i = 680 ∨ i = 681 ∨ i = 682 ∨ i = 683 ∨ i = 684 ∨ i = 685 ∨ i = 686 ∨ i = 687 ∨ i = 688 ∨ i = 689 ∨ i = 690 ∨ i = 691 ∨ i = 692 ∨ i = 693 ∨ i = 694 ∨ i = 695 ∨ i = 696 ∨ i = 697 ∨ i = 698 ∨ i = 699 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_675, cov13_676, cov13_677, cov13_678, cov13_679, cov13_680, cov13_681, cov13_682, cov13_683, cov13_684, cov13_685, cov13_686, cov13_687, cov13_688, cov13_689, cov13_690, cov13_691, cov13_692, cov13_693, cov13_694, cov13_695, cov13_696, cov13_697, cov13_698, cov13_699]

end SymPlGH.Paper.Census
