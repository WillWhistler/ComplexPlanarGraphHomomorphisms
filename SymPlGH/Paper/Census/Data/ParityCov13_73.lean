module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1825 : 1825 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1825 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1826 : 1826 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1826 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1827 : 1827 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1827 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1828 : 1828 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1828 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1829 : 1829 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1829 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1830 : 1830 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1830 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1831 : 1831 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1831 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1832 : 1832 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1832 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1833 : 1833 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1833 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1834 : 1834 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1834 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1835 : 1835 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1835 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1836 : 1836 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1836 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1837 : 1837 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1837 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1838 : 1838 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1838 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1839 : 1839 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1839 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1840 : 1840 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1840 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1841 : 1841 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1841 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1842 : 1842 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1842 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1843 : 1843 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1843 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1844 : 1844 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1844 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1845 : 1845 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1845 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1846 : 1846 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1846 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1847 : 1847 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1847 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1848 : 1848 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1848 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1849 : 1849 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1849 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk73 : ∀ i ∈ List.range' 1825 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1825 ∨ i = 1826 ∨ i = 1827 ∨ i = 1828 ∨ i = 1829 ∨ i = 1830 ∨ i = 1831 ∨ i = 1832 ∨ i = 1833 ∨ i = 1834 ∨ i = 1835 ∨ i = 1836 ∨ i = 1837 ∨ i = 1838 ∨ i = 1839 ∨ i = 1840 ∨ i = 1841 ∨ i = 1842 ∨ i = 1843 ∨ i = 1844 ∨ i = 1845 ∨ i = 1846 ∨ i = 1847 ∨ i = 1848 ∨ i = 1849 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1825, cov13_1826, cov13_1827, cov13_1828, cov13_1829, cov13_1830, cov13_1831, cov13_1832, cov13_1833, cov13_1834, cov13_1835, cov13_1836, cov13_1837, cov13_1838, cov13_1839, cov13_1840, cov13_1841, cov13_1842, cov13_1843, cov13_1844, cov13_1845, cov13_1846, cov13_1847, cov13_1848, cov13_1849]

end SymPlGH.Paper.Census
