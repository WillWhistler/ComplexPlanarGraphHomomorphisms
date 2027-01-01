module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1800 : 1800 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1800 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1801 : 1801 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1801 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1802 : 1802 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1802 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1803 : 1803 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1803 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1804 : 1804 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1804 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1805 : 1805 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1805 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1806 : 1806 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1806 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1807 : 1807 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1807 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1808 : 1808 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1808 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1809 : 1809 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1809 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1810 : 1810 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1810 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1811 : 1811 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1811 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1812 : 1812 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1812 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1813 : 1813 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1813 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1814 : 1814 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1814 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1815 : 1815 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1815 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1816 : 1816 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1816 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1817 : 1817 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1817 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1818 : 1818 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1818 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1819 : 1819 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1819 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1820 : 1820 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1820 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1821 : 1821 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1821 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1822 : 1822 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1822 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1823 : 1823 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1823 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1824 : 1824 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1824 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk72 : ∀ i ∈ List.range' 1800 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1800 ∨ i = 1801 ∨ i = 1802 ∨ i = 1803 ∨ i = 1804 ∨ i = 1805 ∨ i = 1806 ∨ i = 1807 ∨ i = 1808 ∨ i = 1809 ∨ i = 1810 ∨ i = 1811 ∨ i = 1812 ∨ i = 1813 ∨ i = 1814 ∨ i = 1815 ∨ i = 1816 ∨ i = 1817 ∨ i = 1818 ∨ i = 1819 ∨ i = 1820 ∨ i = 1821 ∨ i = 1822 ∨ i = 1823 ∨ i = 1824 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1800, cov13_1801, cov13_1802, cov13_1803, cov13_1804, cov13_1805, cov13_1806, cov13_1807, cov13_1808, cov13_1809, cov13_1810, cov13_1811, cov13_1812, cov13_1813, cov13_1814, cov13_1815, cov13_1816, cov13_1817, cov13_1818, cov13_1819, cov13_1820, cov13_1821, cov13_1822, cov13_1823, cov13_1824]

end SymPlGH.Paper.Census
