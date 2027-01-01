module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2425 : 2425 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2425 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2426 : 2426 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2426 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2427 : 2427 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2427 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2428 : 2428 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2428 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2429 : 2429 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2429 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2430 : 2430 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2430 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 63 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2431 : 2431 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2431 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2432 : 2432 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2432 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2433 : 2433 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2433 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2434 : 2434 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2434 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 77 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2435 : 2435 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2435 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2436 : 2436 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2436 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2437 : 2437 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2437 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2438 : 2438 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2438 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 140 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2439 : 2439 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2439 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2440 : 2440 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2440 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2441 : 2441 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2441 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2442 : 2442 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2442 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 65 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2443 : 2443 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2443 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2444 : 2444 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2444 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2445 : 2445 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2445 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2446 : 2446 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2446 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2447 : 2447 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2447 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2448 : 2448 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2448 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2449 : 2449 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2449 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk97 : ∀ i ∈ List.range' 2425 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2425 ∨ i = 2426 ∨ i = 2427 ∨ i = 2428 ∨ i = 2429 ∨ i = 2430 ∨ i = 2431 ∨ i = 2432 ∨ i = 2433 ∨ i = 2434 ∨ i = 2435 ∨ i = 2436 ∨ i = 2437 ∨ i = 2438 ∨ i = 2439 ∨ i = 2440 ∨ i = 2441 ∨ i = 2442 ∨ i = 2443 ∨ i = 2444 ∨ i = 2445 ∨ i = 2446 ∨ i = 2447 ∨ i = 2448 ∨ i = 2449 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2425, cov13_2426, cov13_2427, cov13_2428, cov13_2429, cov13_2430, cov13_2431, cov13_2432, cov13_2433, cov13_2434, cov13_2435, cov13_2436, cov13_2437, cov13_2438, cov13_2439, cov13_2440, cov13_2441, cov13_2442, cov13_2443, cov13_2444, cov13_2445, cov13_2446, cov13_2447, cov13_2448, cov13_2449]

end SymPlGH.Paper.Census
