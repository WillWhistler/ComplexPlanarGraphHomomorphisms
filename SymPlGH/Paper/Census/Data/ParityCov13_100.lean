module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2500 : 2500 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2500 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2501 : 2501 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2501 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2502 : 2502 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2502 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2503 : 2503 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2503 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2504 : 2504 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2504 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2505 : 2505 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2505 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2506 : 2506 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2506 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2507 : 2507 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2507 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 233 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2508 : 2508 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2508 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 67 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2509 : 2509 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2509 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2510 : 2510 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2510 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2511 : 2511 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2511 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2512 : 2512 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2512 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2513 : 2513 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2513 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 72 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2514 : 2514 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2514 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2515 : 2515 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2515 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2516 : 2516 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2516 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2517 : 2517 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2517 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2518 : 2518 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2518 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2519 : 2519 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2519 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2520 : 2520 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2520 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2521 : 2521 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2521 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2522 : 2522 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2522 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2523 : 2523 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2523 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2524 : 2524 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2524 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk100 : ∀ i ∈ List.range' 2500 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2500 ∨ i = 2501 ∨ i = 2502 ∨ i = 2503 ∨ i = 2504 ∨ i = 2505 ∨ i = 2506 ∨ i = 2507 ∨ i = 2508 ∨ i = 2509 ∨ i = 2510 ∨ i = 2511 ∨ i = 2512 ∨ i = 2513 ∨ i = 2514 ∨ i = 2515 ∨ i = 2516 ∨ i = 2517 ∨ i = 2518 ∨ i = 2519 ∨ i = 2520 ∨ i = 2521 ∨ i = 2522 ∨ i = 2523 ∨ i = 2524 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2500, cov13_2501, cov13_2502, cov13_2503, cov13_2504, cov13_2505, cov13_2506, cov13_2507, cov13_2508, cov13_2509, cov13_2510, cov13_2511, cov13_2512, cov13_2513, cov13_2514, cov13_2515, cov13_2516, cov13_2517, cov13_2518, cov13_2519, cov13_2520, cov13_2521, cov13_2522, cov13_2523, cov13_2524]

end SymPlGH.Paper.Census
