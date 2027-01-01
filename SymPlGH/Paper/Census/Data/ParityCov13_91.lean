module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2275 : 2275 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2275 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2276 : 2276 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2276 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2277 : 2277 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2277 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2278 : 2278 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2278 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2279 : 2279 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2279 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2280 : 2280 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2280 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2281 : 2281 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2281 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2282 : 2282 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2282 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 178 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2283 : 2283 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2283 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2284 : 2284 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2284 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2285 : 2285 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2285 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2286 : 2286 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2286 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2287 : 2287 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2287 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2288 : 2288 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2288 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2289 : 2289 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2289 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2290 : 2290 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2290 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2291 : 2291 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2291 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2292 : 2292 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2292 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 25 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2293 : 2293 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2293 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2294 : 2294 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2294 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2295 : 2295 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2295 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2296 : 2296 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2296 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2297 : 2297 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2297 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2298 : 2298 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2298 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2299 : 2299 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2299 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk91 : ∀ i ∈ List.range' 2275 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2275 ∨ i = 2276 ∨ i = 2277 ∨ i = 2278 ∨ i = 2279 ∨ i = 2280 ∨ i = 2281 ∨ i = 2282 ∨ i = 2283 ∨ i = 2284 ∨ i = 2285 ∨ i = 2286 ∨ i = 2287 ∨ i = 2288 ∨ i = 2289 ∨ i = 2290 ∨ i = 2291 ∨ i = 2292 ∨ i = 2293 ∨ i = 2294 ∨ i = 2295 ∨ i = 2296 ∨ i = 2297 ∨ i = 2298 ∨ i = 2299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2275, cov13_2276, cov13_2277, cov13_2278, cov13_2279, cov13_2280, cov13_2281, cov13_2282, cov13_2283, cov13_2284, cov13_2285, cov13_2286, cov13_2287, cov13_2288, cov13_2289, cov13_2290, cov13_2291, cov13_2292, cov13_2293, cov13_2294, cov13_2295, cov13_2296, cov13_2297, cov13_2298, cov13_2299]

end SymPlGH.Paper.Census
