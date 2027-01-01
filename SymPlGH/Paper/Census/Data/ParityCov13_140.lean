module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3500 : 3500 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3500 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3501 : 3501 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3501 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3502 : 3502 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3502 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3503 : 3503 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3503 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3504 : 3504 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3504 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3505 : 3505 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3505 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3506 : 3506 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3506 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3507 : 3507 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3507 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3508 : 3508 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3508 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3509 : 3509 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3509 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3510 : 3510 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3510 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3511 : 3511 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3511 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3512 : 3512 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3512 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3513 : 3513 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3513 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3514 : 3514 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3514 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3515 : 3515 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3515 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 178 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3516 : 3516 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3516 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3517 : 3517 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3517 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 140 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3518 : 3518 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3518 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3519 : 3519 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3519 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3520 : 3520 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3520 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3521 : 3521 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3521 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 77 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3522 : 3522 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3522 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3523 : 3523 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3523 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3524 : 3524 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3524 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk140 : ∀ i ∈ List.range' 3500 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3500 ∨ i = 3501 ∨ i = 3502 ∨ i = 3503 ∨ i = 3504 ∨ i = 3505 ∨ i = 3506 ∨ i = 3507 ∨ i = 3508 ∨ i = 3509 ∨ i = 3510 ∨ i = 3511 ∨ i = 3512 ∨ i = 3513 ∨ i = 3514 ∨ i = 3515 ∨ i = 3516 ∨ i = 3517 ∨ i = 3518 ∨ i = 3519 ∨ i = 3520 ∨ i = 3521 ∨ i = 3522 ∨ i = 3523 ∨ i = 3524 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3500, cov13_3501, cov13_3502, cov13_3503, cov13_3504, cov13_3505, cov13_3506, cov13_3507, cov13_3508, cov13_3509, cov13_3510, cov13_3511, cov13_3512, cov13_3513, cov13_3514, cov13_3515, cov13_3516, cov13_3517, cov13_3518, cov13_3519, cov13_3520, cov13_3521, cov13_3522, cov13_3523, cov13_3524]

end SymPlGH.Paper.Census
