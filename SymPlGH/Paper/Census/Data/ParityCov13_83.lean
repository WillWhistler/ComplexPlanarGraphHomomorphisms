module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2075 : 2075 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2075 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2076 : 2076 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2076 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2077 : 2077 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2077 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2078 : 2078 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2078 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2079 : 2079 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2079 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2080 : 2080 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2080 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2081 : 2081 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2081 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2082 : 2082 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2082 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2083 : 2083 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2083 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2084 : 2084 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2084 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2085 : 2085 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2085 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2086 : 2086 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2086 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2087 : 2087 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2087 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2088 : 2088 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2088 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2089 : 2089 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2089 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2090 : 2090 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2090 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2091 : 2091 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2091 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2092 : 2092 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2092 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2093 : 2093 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2093 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2094 : 2094 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2094 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2095 : 2095 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2095 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2096 : 2096 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2096 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2097 : 2097 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2097 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2098 : 2098 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2098 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2099 : 2099 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2099 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk83 : ∀ i ∈ List.range' 2075 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2075 ∨ i = 2076 ∨ i = 2077 ∨ i = 2078 ∨ i = 2079 ∨ i = 2080 ∨ i = 2081 ∨ i = 2082 ∨ i = 2083 ∨ i = 2084 ∨ i = 2085 ∨ i = 2086 ∨ i = 2087 ∨ i = 2088 ∨ i = 2089 ∨ i = 2090 ∨ i = 2091 ∨ i = 2092 ∨ i = 2093 ∨ i = 2094 ∨ i = 2095 ∨ i = 2096 ∨ i = 2097 ∨ i = 2098 ∨ i = 2099 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2075, cov13_2076, cov13_2077, cov13_2078, cov13_2079, cov13_2080, cov13_2081, cov13_2082, cov13_2083, cov13_2084, cov13_2085, cov13_2086, cov13_2087, cov13_2088, cov13_2089, cov13_2090, cov13_2091, cov13_2092, cov13_2093, cov13_2094, cov13_2095, cov13_2096, cov13_2097, cov13_2098, cov13_2099]

end SymPlGH.Paper.Census
