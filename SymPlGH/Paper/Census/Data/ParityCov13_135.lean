module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3375 : 3375 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3375 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3376 : 3376 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3376 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3377 : 3377 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3377 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3378 : 3378 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3378 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3379 : 3379 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3379 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3380 : 3380 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3380 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3381 : 3381 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3381 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3382 : 3382 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3382 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3383 : 3383 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3383 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3384 : 3384 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3384 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3385 : 3385 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3385 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3386 : 3386 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3386 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3387 : 3387 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3387 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3388 : 3388 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3388 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3389 : 3389 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3389 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3390 : 3390 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3390 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3391 : 3391 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3391 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3392 : 3392 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3392 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3393 : 3393 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3393 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3394 : 3394 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3394 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3395 : 3395 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3395 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3396 : 3396 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3396 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3397 : 3397 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3397 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3398 : 3398 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3398 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3399 : 3399 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3399 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk135 : ∀ i ∈ List.range' 3375 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3375 ∨ i = 3376 ∨ i = 3377 ∨ i = 3378 ∨ i = 3379 ∨ i = 3380 ∨ i = 3381 ∨ i = 3382 ∨ i = 3383 ∨ i = 3384 ∨ i = 3385 ∨ i = 3386 ∨ i = 3387 ∨ i = 3388 ∨ i = 3389 ∨ i = 3390 ∨ i = 3391 ∨ i = 3392 ∨ i = 3393 ∨ i = 3394 ∨ i = 3395 ∨ i = 3396 ∨ i = 3397 ∨ i = 3398 ∨ i = 3399 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3375, cov13_3376, cov13_3377, cov13_3378, cov13_3379, cov13_3380, cov13_3381, cov13_3382, cov13_3383, cov13_3384, cov13_3385, cov13_3386, cov13_3387, cov13_3388, cov13_3389, cov13_3390, cov13_3391, cov13_3392, cov13_3393, cov13_3394, cov13_3395, cov13_3396, cov13_3397, cov13_3398, cov13_3399]

end SymPlGH.Paper.Census
