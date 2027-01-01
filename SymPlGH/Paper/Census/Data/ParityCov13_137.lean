module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3425 : 3425 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3425 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3426 : 3426 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3426 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3427 : 3427 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3427 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3428 : 3428 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3428 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3429 : 3429 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3429 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3430 : 3430 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3430 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3431 : 3431 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3431 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3432 : 3432 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3432 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3433 : 3433 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3433 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3434 : 3434 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3434 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3435 : 3435 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3435 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3436 : 3436 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3436 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3437 : 3437 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3437 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3438 : 3438 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3438 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3439 : 3439 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3439 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3440 : 3440 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3440 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3441 : 3441 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3441 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3442 : 3442 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3442 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3443 : 3443 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3443 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3444 : 3444 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3444 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3445 : 3445 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3445 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3446 : 3446 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3446 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3447 : 3447 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3447 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3448 : 3448 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3448 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3449 : 3449 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3449 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk137 : ∀ i ∈ List.range' 3425 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3425 ∨ i = 3426 ∨ i = 3427 ∨ i = 3428 ∨ i = 3429 ∨ i = 3430 ∨ i = 3431 ∨ i = 3432 ∨ i = 3433 ∨ i = 3434 ∨ i = 3435 ∨ i = 3436 ∨ i = 3437 ∨ i = 3438 ∨ i = 3439 ∨ i = 3440 ∨ i = 3441 ∨ i = 3442 ∨ i = 3443 ∨ i = 3444 ∨ i = 3445 ∨ i = 3446 ∨ i = 3447 ∨ i = 3448 ∨ i = 3449 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3425, cov13_3426, cov13_3427, cov13_3428, cov13_3429, cov13_3430, cov13_3431, cov13_3432, cov13_3433, cov13_3434, cov13_3435, cov13_3436, cov13_3437, cov13_3438, cov13_3439, cov13_3440, cov13_3441, cov13_3442, cov13_3443, cov13_3444, cov13_3445, cov13_3446, cov13_3447, cov13_3448, cov13_3449]

end SymPlGH.Paper.Census
