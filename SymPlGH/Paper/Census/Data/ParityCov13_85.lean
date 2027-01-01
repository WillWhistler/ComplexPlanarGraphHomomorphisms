module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2125 : 2125 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2125 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2126 : 2126 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2126 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2127 : 2127 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2127 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2128 : 2128 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2128 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 63 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2129 : 2129 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2129 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2130 : 2130 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2130 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2131 : 2131 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2131 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2132 : 2132 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2132 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2133 : 2133 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2133 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2134 : 2134 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2134 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2135 : 2135 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2135 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2136 : 2136 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2136 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2137 : 2137 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2137 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2138 : 2138 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2138 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2139 : 2139 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2139 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2140 : 2140 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2140 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2141 : 2141 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2141 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2142 : 2142 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2142 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2143 : 2143 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2143 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2144 : 2144 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2144 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2145 : 2145 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2145 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2146 : 2146 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2146 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 140 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2147 : 2147 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2147 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2148 : 2148 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2148 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2149 : 2149 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2149 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk85 : ∀ i ∈ List.range' 2125 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2125 ∨ i = 2126 ∨ i = 2127 ∨ i = 2128 ∨ i = 2129 ∨ i = 2130 ∨ i = 2131 ∨ i = 2132 ∨ i = 2133 ∨ i = 2134 ∨ i = 2135 ∨ i = 2136 ∨ i = 2137 ∨ i = 2138 ∨ i = 2139 ∨ i = 2140 ∨ i = 2141 ∨ i = 2142 ∨ i = 2143 ∨ i = 2144 ∨ i = 2145 ∨ i = 2146 ∨ i = 2147 ∨ i = 2148 ∨ i = 2149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2125, cov13_2126, cov13_2127, cov13_2128, cov13_2129, cov13_2130, cov13_2131, cov13_2132, cov13_2133, cov13_2134, cov13_2135, cov13_2136, cov13_2137, cov13_2138, cov13_2139, cov13_2140, cov13_2141, cov13_2142, cov13_2143, cov13_2144, cov13_2145, cov13_2146, cov13_2147, cov13_2148, cov13_2149]

end SymPlGH.Paper.Census
