module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2050 : 2050 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2050 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2051 : 2051 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2051 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2052 : 2052 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2052 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2053 : 2053 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2053 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2054 : 2054 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2054 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2055 : 2055 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2055 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2056 : 2056 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2056 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2057 : 2057 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2057 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2058 : 2058 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2058 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2059 : 2059 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2059 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2060 : 2060 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2060 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2061 : 2061 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2061 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2062 : 2062 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2062 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2063 : 2063 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2063 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2064 : 2064 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2064 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2065 : 2065 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2065 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 110 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2066 : 2066 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2066 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2067 : 2067 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2067 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2068 : 2068 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2068 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2069 : 2069 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2069 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2070 : 2070 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2070 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2071 : 2071 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2071 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2072 : 2072 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2072 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2073 : 2073 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2073 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2074 : 2074 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2074 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk82 : ∀ i ∈ List.range' 2050 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2050 ∨ i = 2051 ∨ i = 2052 ∨ i = 2053 ∨ i = 2054 ∨ i = 2055 ∨ i = 2056 ∨ i = 2057 ∨ i = 2058 ∨ i = 2059 ∨ i = 2060 ∨ i = 2061 ∨ i = 2062 ∨ i = 2063 ∨ i = 2064 ∨ i = 2065 ∨ i = 2066 ∨ i = 2067 ∨ i = 2068 ∨ i = 2069 ∨ i = 2070 ∨ i = 2071 ∨ i = 2072 ∨ i = 2073 ∨ i = 2074 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2050, cov13_2051, cov13_2052, cov13_2053, cov13_2054, cov13_2055, cov13_2056, cov13_2057, cov13_2058, cov13_2059, cov13_2060, cov13_2061, cov13_2062, cov13_2063, cov13_2064, cov13_2065, cov13_2066, cov13_2067, cov13_2068, cov13_2069, cov13_2070, cov13_2071, cov13_2072, cov13_2073, cov13_2074]

end SymPlGH.Paper.Census
