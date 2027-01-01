module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1725 : 1725 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1725 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1726 : 1726 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1726 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1727 : 1727 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1727 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1728 : 1728 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1728 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1729 : 1729 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1729 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1730 : 1730 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1730 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1731 : 1731 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1731 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1732 : 1732 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1732 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1733 : 1733 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1733 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1734 : 1734 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1734 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1735 : 1735 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1735 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1736 : 1736 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1736 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1737 : 1737 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1737 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1738 : 1738 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1738 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1739 : 1739 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1739 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1740 : 1740 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1740 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1741 : 1741 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1741 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1742 : 1742 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1742 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1743 : 1743 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1743 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1744 : 1744 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1744 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1745 : 1745 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1745 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1746 : 1746 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1746 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1747 : 1747 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1747 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1748 : 1748 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1748 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1749 : 1749 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1749 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk69 : ∀ i ∈ List.range' 1725 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1725 ∨ i = 1726 ∨ i = 1727 ∨ i = 1728 ∨ i = 1729 ∨ i = 1730 ∨ i = 1731 ∨ i = 1732 ∨ i = 1733 ∨ i = 1734 ∨ i = 1735 ∨ i = 1736 ∨ i = 1737 ∨ i = 1738 ∨ i = 1739 ∨ i = 1740 ∨ i = 1741 ∨ i = 1742 ∨ i = 1743 ∨ i = 1744 ∨ i = 1745 ∨ i = 1746 ∨ i = 1747 ∨ i = 1748 ∨ i = 1749 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1725, cov13_1726, cov13_1727, cov13_1728, cov13_1729, cov13_1730, cov13_1731, cov13_1732, cov13_1733, cov13_1734, cov13_1735, cov13_1736, cov13_1737, cov13_1738, cov13_1739, cov13_1740, cov13_1741, cov13_1742, cov13_1743, cov13_1744, cov13_1745, cov13_1746, cov13_1747, cov13_1748, cov13_1749]

end SymPlGH.Paper.Census
