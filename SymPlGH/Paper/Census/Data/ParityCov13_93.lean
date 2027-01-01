module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2325 : 2325 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2325 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2326 : 2326 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2326 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2327 : 2327 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2327 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2328 : 2328 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2328 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2329 : 2329 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2329 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2330 : 2330 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2330 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2331 : 2331 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2331 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2332 : 2332 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2332 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2333 : 2333 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2333 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2334 : 2334 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2334 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2335 : 2335 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2335 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2336 : 2336 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2336 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_62.getD 140 ⟨0, .loop 0, 0, []⟩, steps13_sub62 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2337 : 2337 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2337 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2338 : 2338 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2338 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2339 : 2339 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2339 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2340 : 2340 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2340 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2341 : 2341 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2341 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2342 : 2342 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2342 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2343 : 2343 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2343 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2344 : 2344 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2344 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2345 : 2345 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2345 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2346 : 2346 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2346 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2347 : 2347 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2347 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2348 : 2348 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2348 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2349 : 2349 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2349 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk93 : ∀ i ∈ List.range' 2325 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2325 ∨ i = 2326 ∨ i = 2327 ∨ i = 2328 ∨ i = 2329 ∨ i = 2330 ∨ i = 2331 ∨ i = 2332 ∨ i = 2333 ∨ i = 2334 ∨ i = 2335 ∨ i = 2336 ∨ i = 2337 ∨ i = 2338 ∨ i = 2339 ∨ i = 2340 ∨ i = 2341 ∨ i = 2342 ∨ i = 2343 ∨ i = 2344 ∨ i = 2345 ∨ i = 2346 ∨ i = 2347 ∨ i = 2348 ∨ i = 2349 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2325, cov13_2326, cov13_2327, cov13_2328, cov13_2329, cov13_2330, cov13_2331, cov13_2332, cov13_2333, cov13_2334, cov13_2335, cov13_2336, cov13_2337, cov13_2338, cov13_2339, cov13_2340, cov13_2341, cov13_2342, cov13_2343, cov13_2344, cov13_2345, cov13_2346, cov13_2347, cov13_2348, cov13_2349]

end SymPlGH.Paper.Census
