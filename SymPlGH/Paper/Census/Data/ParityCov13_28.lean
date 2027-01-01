module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_700 : 700 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 700 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_701 : 701 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 701 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_702 : 702 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 702 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_703 : 703 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 703 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_704 : 704 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 704 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_705 : 705 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 705 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_706 : 706 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 706 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_707 : 707 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 707 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_708 : 708 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 708 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_709 : 709 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 709 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_710 : 710 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 710 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_711 : 711 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 711 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_712 : 712 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 712 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 32 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_713 : 713 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 713 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_714 : 714 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 714 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_715 : 715 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 715 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_716 : 716 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 716 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_717 : 717 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 717 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_718 : 718 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 718 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_719 : 719 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 719 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_720 : 720 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 720 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_721 : 721 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 721 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_722 : 722 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 722 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_723 : 723 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 723 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_724 : 724 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 724 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk28 : ∀ i ∈ List.range' 700 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 700 ∨ i = 701 ∨ i = 702 ∨ i = 703 ∨ i = 704 ∨ i = 705 ∨ i = 706 ∨ i = 707 ∨ i = 708 ∨ i = 709 ∨ i = 710 ∨ i = 711 ∨ i = 712 ∨ i = 713 ∨ i = 714 ∨ i = 715 ∨ i = 716 ∨ i = 717 ∨ i = 718 ∨ i = 719 ∨ i = 720 ∨ i = 721 ∨ i = 722 ∨ i = 723 ∨ i = 724 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_700, cov13_701, cov13_702, cov13_703, cov13_704, cov13_705, cov13_706, cov13_707, cov13_708, cov13_709, cov13_710, cov13_711, cov13_712, cov13_713, cov13_714, cov13_715, cov13_716, cov13_717, cov13_718, cov13_719, cov13_720, cov13_721, cov13_722, cov13_723, cov13_724]

end SymPlGH.Paper.Census
