module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2375 : 2375 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2375 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2376 : 2376 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2376 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2377 : 2377 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2377 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 181 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2378 : 2378 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2378 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2379 : 2379 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2379 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2380 : 2380 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2380 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2381 : 2381 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2381 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2382 : 2382 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2382 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2383 : 2383 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2383 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2384 : 2384 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2384 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2385 : 2385 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2385 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2386 : 2386 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2386 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2387 : 2387 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2387 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2388 : 2388 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2388 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2389 : 2389 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2389 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 210 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2390 : 2390 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2390 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2391 : 2391 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2391 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2392 : 2392 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2392 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 65 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2393 : 2393 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2393 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2394 : 2394 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2394 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2395 : 2395 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2395 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2396 : 2396 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2396 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2397 : 2397 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2397 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2398 : 2398 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2398 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2399 : 2399 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2399 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk95 : ∀ i ∈ List.range' 2375 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2375 ∨ i = 2376 ∨ i = 2377 ∨ i = 2378 ∨ i = 2379 ∨ i = 2380 ∨ i = 2381 ∨ i = 2382 ∨ i = 2383 ∨ i = 2384 ∨ i = 2385 ∨ i = 2386 ∨ i = 2387 ∨ i = 2388 ∨ i = 2389 ∨ i = 2390 ∨ i = 2391 ∨ i = 2392 ∨ i = 2393 ∨ i = 2394 ∨ i = 2395 ∨ i = 2396 ∨ i = 2397 ∨ i = 2398 ∨ i = 2399 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2375, cov13_2376, cov13_2377, cov13_2378, cov13_2379, cov13_2380, cov13_2381, cov13_2382, cov13_2383, cov13_2384, cov13_2385, cov13_2386, cov13_2387, cov13_2388, cov13_2389, cov13_2390, cov13_2391, cov13_2392, cov13_2393, cov13_2394, cov13_2395, cov13_2396, cov13_2397, cov13_2398, cov13_2399]

end SymPlGH.Paper.Census
