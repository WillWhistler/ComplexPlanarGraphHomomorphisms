module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2350 : 2350 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2350 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2351 : 2351 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2351 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2352 : 2352 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2352 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2353 : 2353 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2353 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2354 : 2354 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2354 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2355 : 2355 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2355 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2356 : 2356 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2356 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2357 : 2357 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2357 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2358 : 2358 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2358 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2359 : 2359 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2359 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2360 : 2360 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2360 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2361 : 2361 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2361 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2362 : 2362 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2362 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2363 : 2363 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2363 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2364 : 2364 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2364 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2365 : 2365 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2365 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2366 : 2366 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2366 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2367 : 2367 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2367 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2368 : 2368 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2368 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2369 : 2369 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2369 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2370 : 2370 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2370 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2371 : 2371 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2371 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2372 : 2372 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2372 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2373 : 2373 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2373 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2374 : 2374 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2374 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk94 : ∀ i ∈ List.range' 2350 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2350 ∨ i = 2351 ∨ i = 2352 ∨ i = 2353 ∨ i = 2354 ∨ i = 2355 ∨ i = 2356 ∨ i = 2357 ∨ i = 2358 ∨ i = 2359 ∨ i = 2360 ∨ i = 2361 ∨ i = 2362 ∨ i = 2363 ∨ i = 2364 ∨ i = 2365 ∨ i = 2366 ∨ i = 2367 ∨ i = 2368 ∨ i = 2369 ∨ i = 2370 ∨ i = 2371 ∨ i = 2372 ∨ i = 2373 ∨ i = 2374 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2350, cov13_2351, cov13_2352, cov13_2353, cov13_2354, cov13_2355, cov13_2356, cov13_2357, cov13_2358, cov13_2359, cov13_2360, cov13_2361, cov13_2362, cov13_2363, cov13_2364, cov13_2365, cov13_2366, cov13_2367, cov13_2368, cov13_2369, cov13_2370, cov13_2371, cov13_2372, cov13_2373, cov13_2374]

end SymPlGH.Paper.Census
