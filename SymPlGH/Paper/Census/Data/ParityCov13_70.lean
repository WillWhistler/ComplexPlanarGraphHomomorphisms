module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1750 : 1750 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1750 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1751 : 1751 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1751 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1752 : 1752 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1752 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1753 : 1753 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1753 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1754 : 1754 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1754 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1755 : 1755 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1755 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1756 : 1756 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1756 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1757 : 1757 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1757 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1758 : 1758 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1758 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1759 : 1759 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1759 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1760 : 1760 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1760 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1761 : 1761 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1761 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1762 : 1762 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1762 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1763 : 1763 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1763 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1764 : 1764 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1764 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1765 : 1765 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1765 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1766 : 1766 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1766 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1767 : 1767 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1767 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1768 : 1768 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1768 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1769 : 1769 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1769 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1770 : 1770 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1770 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1771 : 1771 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1771 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1772 : 1772 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1772 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1773 : 1773 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1773 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1774 : 1774 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1774 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk70 : ∀ i ∈ List.range' 1750 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1750 ∨ i = 1751 ∨ i = 1752 ∨ i = 1753 ∨ i = 1754 ∨ i = 1755 ∨ i = 1756 ∨ i = 1757 ∨ i = 1758 ∨ i = 1759 ∨ i = 1760 ∨ i = 1761 ∨ i = 1762 ∨ i = 1763 ∨ i = 1764 ∨ i = 1765 ∨ i = 1766 ∨ i = 1767 ∨ i = 1768 ∨ i = 1769 ∨ i = 1770 ∨ i = 1771 ∨ i = 1772 ∨ i = 1773 ∨ i = 1774 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1750, cov13_1751, cov13_1752, cov13_1753, cov13_1754, cov13_1755, cov13_1756, cov13_1757, cov13_1758, cov13_1759, cov13_1760, cov13_1761, cov13_1762, cov13_1763, cov13_1764, cov13_1765, cov13_1766, cov13_1767, cov13_1768, cov13_1769, cov13_1770, cov13_1771, cov13_1772, cov13_1773, cov13_1774]

end SymPlGH.Paper.Census
