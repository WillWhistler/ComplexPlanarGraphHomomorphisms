module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_400 : 400 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 400 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_401 : 401 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 401 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_402 : 402 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 402 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_403 : 403 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 403 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_404 : 404 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 404 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_405 : 405 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 405 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_406 : 406 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 406 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_407 : 407 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 407 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_408 : 408 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 408 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_409 : 409 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 409 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_410 : 410 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 410 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_411 : 411 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 411 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_412 : 412 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 412 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_413 : 413 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 413 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_414 : 414 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 414 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_415 : 415 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 415 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_416 : 416 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 416 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_417 : 417 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 417 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_418 : 418 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 418 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_419 : 419 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 419 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_420 : 420 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 420 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_421 : 421 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 421 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_422 : 422 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 422 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_423 : 423 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 423 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_424 : 424 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 424 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk16 : ∀ i ∈ List.range' 400 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 400 ∨ i = 401 ∨ i = 402 ∨ i = 403 ∨ i = 404 ∨ i = 405 ∨ i = 406 ∨ i = 407 ∨ i = 408 ∨ i = 409 ∨ i = 410 ∨ i = 411 ∨ i = 412 ∨ i = 413 ∨ i = 414 ∨ i = 415 ∨ i = 416 ∨ i = 417 ∨ i = 418 ∨ i = 419 ∨ i = 420 ∨ i = 421 ∨ i = 422 ∨ i = 423 ∨ i = 424 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_400, cov13_401, cov13_402, cov13_403, cov13_404, cov13_405, cov13_406, cov13_407, cov13_408, cov13_409, cov13_410, cov13_411, cov13_412, cov13_413, cov13_414, cov13_415, cov13_416, cov13_417, cov13_418, cov13_419, cov13_420, cov13_421, cov13_422, cov13_423, cov13_424]

end SymPlGH.Paper.Census
