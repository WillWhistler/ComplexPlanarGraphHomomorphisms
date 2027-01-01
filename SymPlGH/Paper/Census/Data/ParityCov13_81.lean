module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2025 : 2025 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2025 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 32 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2026 : 2026 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2026 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 201 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2027 : 2027 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2027 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2028 : 2028 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2028 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2029 : 2029 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2029 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2030 : 2030 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2030 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2031 : 2031 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2031 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2032 : 2032 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2032 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2033 : 2033 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2033 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2034 : 2034 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2034 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2035 : 2035 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2035 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2036 : 2036 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2036 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2037 : 2037 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2037 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2038 : 2038 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2038 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2039 : 2039 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2039 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2040 : 2040 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2040 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2041 : 2041 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2041 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2042 : 2042 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2042 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2043 : 2043 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2043 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 31 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2044 : 2044 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2044 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2045 : 2045 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2045 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2046 : 2046 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2046 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2047 : 2047 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2047 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 210 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2048 : 2048 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2048 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2049 : 2049 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2049 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk81 : ∀ i ∈ List.range' 2025 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2025 ∨ i = 2026 ∨ i = 2027 ∨ i = 2028 ∨ i = 2029 ∨ i = 2030 ∨ i = 2031 ∨ i = 2032 ∨ i = 2033 ∨ i = 2034 ∨ i = 2035 ∨ i = 2036 ∨ i = 2037 ∨ i = 2038 ∨ i = 2039 ∨ i = 2040 ∨ i = 2041 ∨ i = 2042 ∨ i = 2043 ∨ i = 2044 ∨ i = 2045 ∨ i = 2046 ∨ i = 2047 ∨ i = 2048 ∨ i = 2049 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2025, cov13_2026, cov13_2027, cov13_2028, cov13_2029, cov13_2030, cov13_2031, cov13_2032, cov13_2033, cov13_2034, cov13_2035, cov13_2036, cov13_2037, cov13_2038, cov13_2039, cov13_2040, cov13_2041, cov13_2042, cov13_2043, cov13_2044, cov13_2045, cov13_2046, cov13_2047, cov13_2048, cov13_2049]

end SymPlGH.Paper.Census
