module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1875 : 1875 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1875 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1876 : 1876 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1876 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1877 : 1877 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1877 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1878 : 1878 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1878 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1879 : 1879 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1879 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1880 : 1880 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1880 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1881 : 1881 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1881 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1882 : 1882 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1882 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1883 : 1883 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1883 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1884 : 1884 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1884 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1885 : 1885 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1885 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1886 : 1886 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1886 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1887 : 1887 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1887 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1888 : 1888 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1888 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1889 : 1889 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1889 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1890 : 1890 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1890 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1891 : 1891 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1891 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1892 : 1892 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1892 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1893 : 1893 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1893 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1894 : 1894 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1894 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1895 : 1895 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1895 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1896 : 1896 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1896 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1897 : 1897 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1897 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1898 : 1898 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1898 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1899 : 1899 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1899 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk75 : ∀ i ∈ List.range' 1875 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1875 ∨ i = 1876 ∨ i = 1877 ∨ i = 1878 ∨ i = 1879 ∨ i = 1880 ∨ i = 1881 ∨ i = 1882 ∨ i = 1883 ∨ i = 1884 ∨ i = 1885 ∨ i = 1886 ∨ i = 1887 ∨ i = 1888 ∨ i = 1889 ∨ i = 1890 ∨ i = 1891 ∨ i = 1892 ∨ i = 1893 ∨ i = 1894 ∨ i = 1895 ∨ i = 1896 ∨ i = 1897 ∨ i = 1898 ∨ i = 1899 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1875, cov13_1876, cov13_1877, cov13_1878, cov13_1879, cov13_1880, cov13_1881, cov13_1882, cov13_1883, cov13_1884, cov13_1885, cov13_1886, cov13_1887, cov13_1888, cov13_1889, cov13_1890, cov13_1891, cov13_1892, cov13_1893, cov13_1894, cov13_1895, cov13_1896, cov13_1897, cov13_1898, cov13_1899]

end SymPlGH.Paper.Census
