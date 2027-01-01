module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_725 : 725 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 725 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_726 : 726 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 726 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_727 : 727 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 727 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 178 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_728 : 728 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 728 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_729 : 729 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 729 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_730 : 730 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 730 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_731 : 731 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 731 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_732 : 732 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 732 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_733 : 733 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 733 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_734 : 734 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 734 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_735 : 735 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 735 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_736 : 736 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 736 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_737 : 737 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 737 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_738 : 738 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 738 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_739 : 739 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 739 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_740 : 740 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 740 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_741 : 741 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 741 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_742 : 742 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 742 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_743 : 743 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 743 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_744 : 744 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 744 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_745 : 745 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 745 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_746 : 746 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 746 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_747 : 747 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 747 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_748 : 748 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 748 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_749 : 749 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 749 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk29 : ∀ i ∈ List.range' 725 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 725 ∨ i = 726 ∨ i = 727 ∨ i = 728 ∨ i = 729 ∨ i = 730 ∨ i = 731 ∨ i = 732 ∨ i = 733 ∨ i = 734 ∨ i = 735 ∨ i = 736 ∨ i = 737 ∨ i = 738 ∨ i = 739 ∨ i = 740 ∨ i = 741 ∨ i = 742 ∨ i = 743 ∨ i = 744 ∨ i = 745 ∨ i = 746 ∨ i = 747 ∨ i = 748 ∨ i = 749 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_725, cov13_726, cov13_727, cov13_728, cov13_729, cov13_730, cov13_731, cov13_732, cov13_733, cov13_734, cov13_735, cov13_736, cov13_737, cov13_738, cov13_739, cov13_740, cov13_741, cov13_742, cov13_743, cov13_744, cov13_745, cov13_746, cov13_747, cov13_748, cov13_749]

end SymPlGH.Paper.Census
