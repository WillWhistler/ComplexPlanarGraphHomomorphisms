module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2450 : 2450 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2450 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2451 : 2451 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2451 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2452 : 2452 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2452 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2453 : 2453 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2453 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2454 : 2454 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2454 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2455 : 2455 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2455 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2456 : 2456 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2456 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2457 : 2457 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2457 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2458 : 2458 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2458 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2459 : 2459 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2459 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2460 : 2460 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2460 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2461 : 2461 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2461 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2462 : 2462 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2462 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2463 : 2463 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2463 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2464 : 2464 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2464 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2465 : 2465 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2465 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2466 : 2466 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2466 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2467 : 2467 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2467 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2468 : 2468 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2468 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 77 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2469 : 2469 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2469 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2470 : 2470 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2470 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2471 : 2471 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2471 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2472 : 2472 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2472 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2473 : 2473 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2473 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2474 : 2474 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2474 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk98 : ∀ i ∈ List.range' 2450 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2450 ∨ i = 2451 ∨ i = 2452 ∨ i = 2453 ∨ i = 2454 ∨ i = 2455 ∨ i = 2456 ∨ i = 2457 ∨ i = 2458 ∨ i = 2459 ∨ i = 2460 ∨ i = 2461 ∨ i = 2462 ∨ i = 2463 ∨ i = 2464 ∨ i = 2465 ∨ i = 2466 ∨ i = 2467 ∨ i = 2468 ∨ i = 2469 ∨ i = 2470 ∨ i = 2471 ∨ i = 2472 ∨ i = 2473 ∨ i = 2474 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2450, cov13_2451, cov13_2452, cov13_2453, cov13_2454, cov13_2455, cov13_2456, cov13_2457, cov13_2458, cov13_2459, cov13_2460, cov13_2461, cov13_2462, cov13_2463, cov13_2464, cov13_2465, cov13_2466, cov13_2467, cov13_2468, cov13_2469, cov13_2470, cov13_2471, cov13_2472, cov13_2473, cov13_2474]

end SymPlGH.Paper.Census
