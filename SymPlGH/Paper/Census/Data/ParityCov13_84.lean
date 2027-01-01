module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2100 : 2100 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2100 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2101 : 2101 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2101 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2102 : 2102 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2102 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2103 : 2103 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2103 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2104 : 2104 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2104 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2105 : 2105 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2105 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2106 : 2106 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2106 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2107 : 2107 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2107 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2108 : 2108 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2108 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2109 : 2109 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2109 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2110 : 2110 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2110 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2111 : 2111 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2111 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2112 : 2112 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2112 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2113 : 2113 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2113 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2114 : 2114 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2114 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2115 : 2115 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2115 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2116 : 2116 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2116 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 77 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2117 : 2117 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2117 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2118 : 2118 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2118 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2119 : 2119 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2119 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2120 : 2120 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2120 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2121 : 2121 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2121 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2122 : 2122 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2122 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2123 : 2123 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2123 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2124 : 2124 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2124 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk84 : ∀ i ∈ List.range' 2100 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2100 ∨ i = 2101 ∨ i = 2102 ∨ i = 2103 ∨ i = 2104 ∨ i = 2105 ∨ i = 2106 ∨ i = 2107 ∨ i = 2108 ∨ i = 2109 ∨ i = 2110 ∨ i = 2111 ∨ i = 2112 ∨ i = 2113 ∨ i = 2114 ∨ i = 2115 ∨ i = 2116 ∨ i = 2117 ∨ i = 2118 ∨ i = 2119 ∨ i = 2120 ∨ i = 2121 ∨ i = 2122 ∨ i = 2123 ∨ i = 2124 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2100, cov13_2101, cov13_2102, cov13_2103, cov13_2104, cov13_2105, cov13_2106, cov13_2107, cov13_2108, cov13_2109, cov13_2110, cov13_2111, cov13_2112, cov13_2113, cov13_2114, cov13_2115, cov13_2116, cov13_2117, cov13_2118, cov13_2119, cov13_2120, cov13_2121, cov13_2122, cov13_2123, cov13_2124]

end SymPlGH.Paper.Census
