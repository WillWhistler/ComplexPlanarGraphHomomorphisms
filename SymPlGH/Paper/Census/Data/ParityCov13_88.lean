module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2200 : 2200 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2200 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2201 : 2201 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2201 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2202 : 2202 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2202 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2203 : 2203 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2203 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2204 : 2204 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2204 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2205 : 2205 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2205 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2206 : 2206 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2206 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2207 : 2207 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2207 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2208 : 2208 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2208 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2209 : 2209 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2209 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2210 : 2210 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2210 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2211 : 2211 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2211 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2212 : 2212 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2212 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2213 : 2213 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2213 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2214 : 2214 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2214 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2215 : 2215 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2215 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2216 : 2216 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2216 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2217 : 2217 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2217 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2218 : 2218 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2218 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2219 : 2219 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2219 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2220 : 2220 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2220 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2221 : 2221 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2221 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2222 : 2222 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2222 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2223 : 2223 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2223 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2224 : 2224 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2224 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk88 : ∀ i ∈ List.range' 2200 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2200 ∨ i = 2201 ∨ i = 2202 ∨ i = 2203 ∨ i = 2204 ∨ i = 2205 ∨ i = 2206 ∨ i = 2207 ∨ i = 2208 ∨ i = 2209 ∨ i = 2210 ∨ i = 2211 ∨ i = 2212 ∨ i = 2213 ∨ i = 2214 ∨ i = 2215 ∨ i = 2216 ∨ i = 2217 ∨ i = 2218 ∨ i = 2219 ∨ i = 2220 ∨ i = 2221 ∨ i = 2222 ∨ i = 2223 ∨ i = 2224 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2200, cov13_2201, cov13_2202, cov13_2203, cov13_2204, cov13_2205, cov13_2206, cov13_2207, cov13_2208, cov13_2209, cov13_2210, cov13_2211, cov13_2212, cov13_2213, cov13_2214, cov13_2215, cov13_2216, cov13_2217, cov13_2218, cov13_2219, cov13_2220, cov13_2221, cov13_2222, cov13_2223, cov13_2224]

end SymPlGH.Paper.Census
