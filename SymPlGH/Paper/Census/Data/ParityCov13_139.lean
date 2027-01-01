module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3475 : 3475 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3475 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 105 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3476 : 3476 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3476 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3477 : 3477 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3477 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3478 : 3478 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3478 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3479 : 3479 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3479 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3480 : 3480 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3480 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3481 : 3481 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3481 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3482 : 3482 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3482 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3483 : 3483 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3483 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3484 : 3484 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3484 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3485 : 3485 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3485 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3486 : 3486 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3486 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3487 : 3487 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3487 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3488 : 3488 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3488 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3489 : 3489 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3489 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3490 : 3490 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3490 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3491 : 3491 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3491 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3492 : 3492 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3492 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3493 : 3493 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3493 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3494 : 3494 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3494 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3495 : 3495 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3495 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3496 : 3496 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3496 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3497 : 3497 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3497 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3498 : 3498 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3498 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3499 : 3499 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3499 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk139 : ∀ i ∈ List.range' 3475 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3475 ∨ i = 3476 ∨ i = 3477 ∨ i = 3478 ∨ i = 3479 ∨ i = 3480 ∨ i = 3481 ∨ i = 3482 ∨ i = 3483 ∨ i = 3484 ∨ i = 3485 ∨ i = 3486 ∨ i = 3487 ∨ i = 3488 ∨ i = 3489 ∨ i = 3490 ∨ i = 3491 ∨ i = 3492 ∨ i = 3493 ∨ i = 3494 ∨ i = 3495 ∨ i = 3496 ∨ i = 3497 ∨ i = 3498 ∨ i = 3499 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3475, cov13_3476, cov13_3477, cov13_3478, cov13_3479, cov13_3480, cov13_3481, cov13_3482, cov13_3483, cov13_3484, cov13_3485, cov13_3486, cov13_3487, cov13_3488, cov13_3489, cov13_3490, cov13_3491, cov13_3492, cov13_3493, cov13_3494, cov13_3495, cov13_3496, cov13_3497, cov13_3498, cov13_3499]

end SymPlGH.Paper.Census
