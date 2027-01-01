module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1850 : 1850 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1850 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1851 : 1851 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1851 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1852 : 1852 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1852 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1853 : 1853 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1853 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1854 : 1854 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1854 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1855 : 1855 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1855 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1856 : 1856 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1856 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1857 : 1857 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1857 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1858 : 1858 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1858 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1859 : 1859 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1859 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1860 : 1860 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1860 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1861 : 1861 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1861 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1862 : 1862 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1862 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 67 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1863 : 1863 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1863 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1864 : 1864 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1864 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1865 : 1865 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1865 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1866 : 1866 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1866 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1867 : 1867 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1867 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1868 : 1868 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1868 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1869 : 1869 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1869 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1870 : 1870 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1870 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1871 : 1871 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1871 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1872 : 1872 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1872 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1873 : 1873 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1873 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1874 : 1874 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1874 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk74 : ∀ i ∈ List.range' 1850 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1850 ∨ i = 1851 ∨ i = 1852 ∨ i = 1853 ∨ i = 1854 ∨ i = 1855 ∨ i = 1856 ∨ i = 1857 ∨ i = 1858 ∨ i = 1859 ∨ i = 1860 ∨ i = 1861 ∨ i = 1862 ∨ i = 1863 ∨ i = 1864 ∨ i = 1865 ∨ i = 1866 ∨ i = 1867 ∨ i = 1868 ∨ i = 1869 ∨ i = 1870 ∨ i = 1871 ∨ i = 1872 ∨ i = 1873 ∨ i = 1874 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1850, cov13_1851, cov13_1852, cov13_1853, cov13_1854, cov13_1855, cov13_1856, cov13_1857, cov13_1858, cov13_1859, cov13_1860, cov13_1861, cov13_1862, cov13_1863, cov13_1864, cov13_1865, cov13_1866, cov13_1867, cov13_1868, cov13_1869, cov13_1870, cov13_1871, cov13_1872, cov13_1873, cov13_1874]

end SymPlGH.Paper.Census
