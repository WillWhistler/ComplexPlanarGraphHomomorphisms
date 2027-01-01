module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2400 : 2400 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2400 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 210 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2401 : 2401 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2401 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2402 : 2402 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2402 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2403 : 2403 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2403 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2404 : 2404 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2404 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2405 : 2405 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2405 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2406 : 2406 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2406 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2407 : 2407 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2407 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2408 : 2408 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2408 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2409 : 2409 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2409 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2410 : 2410 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2410 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2411 : 2411 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2411 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2412 : 2412 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2412 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2413 : 2413 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2413 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2414 : 2414 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2414 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2415 : 2415 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2415 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2416 : 2416 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2416 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2417 : 2417 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2417 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2418 : 2418 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2418 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2419 : 2419 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2419 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2420 : 2420 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2420 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2421 : 2421 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2421 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2422 : 2422 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2422 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2423 : 2423 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2423 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2424 : 2424 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2424 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk96 : ∀ i ∈ List.range' 2400 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2400 ∨ i = 2401 ∨ i = 2402 ∨ i = 2403 ∨ i = 2404 ∨ i = 2405 ∨ i = 2406 ∨ i = 2407 ∨ i = 2408 ∨ i = 2409 ∨ i = 2410 ∨ i = 2411 ∨ i = 2412 ∨ i = 2413 ∨ i = 2414 ∨ i = 2415 ∨ i = 2416 ∨ i = 2417 ∨ i = 2418 ∨ i = 2419 ∨ i = 2420 ∨ i = 2421 ∨ i = 2422 ∨ i = 2423 ∨ i = 2424 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2400, cov13_2401, cov13_2402, cov13_2403, cov13_2404, cov13_2405, cov13_2406, cov13_2407, cov13_2408, cov13_2409, cov13_2410, cov13_2411, cov13_2412, cov13_2413, cov13_2414, cov13_2415, cov13_2416, cov13_2417, cov13_2418, cov13_2419, cov13_2420, cov13_2421, cov13_2422, cov13_2423, cov13_2424]

end SymPlGH.Paper.Census
