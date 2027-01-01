module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1900 : 1900 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1900 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1901 : 1901 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1901 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1902 : 1902 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1902 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1903 : 1903 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1903 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1904 : 1904 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1904 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1905 : 1905 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1905 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1906 : 1906 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1906 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1907 : 1907 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1907 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1908 : 1908 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1908 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1909 : 1909 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1909 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1910 : 1910 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1910 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1911 : 1911 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1911 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1912 : 1912 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1912 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1913 : 1913 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1913 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1914 : 1914 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1914 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1915 : 1915 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1915 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1916 : 1916 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1916 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1917 : 1917 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1917 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1918 : 1918 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1918 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1919 : 1919 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1919 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1920 : 1920 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1920 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1921 : 1921 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1921 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1922 : 1922 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1922 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1923 : 1923 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1923 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1924 : 1924 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1924 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk76 : ∀ i ∈ List.range' 1900 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1900 ∨ i = 1901 ∨ i = 1902 ∨ i = 1903 ∨ i = 1904 ∨ i = 1905 ∨ i = 1906 ∨ i = 1907 ∨ i = 1908 ∨ i = 1909 ∨ i = 1910 ∨ i = 1911 ∨ i = 1912 ∨ i = 1913 ∨ i = 1914 ∨ i = 1915 ∨ i = 1916 ∨ i = 1917 ∨ i = 1918 ∨ i = 1919 ∨ i = 1920 ∨ i = 1921 ∨ i = 1922 ∨ i = 1923 ∨ i = 1924 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1900, cov13_1901, cov13_1902, cov13_1903, cov13_1904, cov13_1905, cov13_1906, cov13_1907, cov13_1908, cov13_1909, cov13_1910, cov13_1911, cov13_1912, cov13_1913, cov13_1914, cov13_1915, cov13_1916, cov13_1917, cov13_1918, cov13_1919, cov13_1920, cov13_1921, cov13_1922, cov13_1923, cov13_1924]

end SymPlGH.Paper.Census
