module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_500 : 500 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 500 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_501 : 501 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 501 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 29 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_502 : 502 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 502 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_503 : 503 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 503 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_504 : 504 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 504 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_505 : 505 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 505 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_506 : 506 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 506 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_507 : 507 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 507 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_508 : 508 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 508 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_509 : 509 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 509 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_510 : 510 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 510 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_511 : 511 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 511 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_512 : 512 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 512 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_513 : 513 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 513 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_514 : 514 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 514 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_515 : 515 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 515 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_516 : 516 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 516 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_517 : 517 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 517 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_518 : 518 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 518 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_519 : 519 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 519 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_520 : 520 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 520 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_521 : 521 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 521 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_522 : 522 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 522 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_523 : 523 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 523 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_524 : 524 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 524 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk20 : ∀ i ∈ List.range' 500 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 500 ∨ i = 501 ∨ i = 502 ∨ i = 503 ∨ i = 504 ∨ i = 505 ∨ i = 506 ∨ i = 507 ∨ i = 508 ∨ i = 509 ∨ i = 510 ∨ i = 511 ∨ i = 512 ∨ i = 513 ∨ i = 514 ∨ i = 515 ∨ i = 516 ∨ i = 517 ∨ i = 518 ∨ i = 519 ∨ i = 520 ∨ i = 521 ∨ i = 522 ∨ i = 523 ∨ i = 524 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_500, cov13_501, cov13_502, cov13_503, cov13_504, cov13_505, cov13_506, cov13_507, cov13_508, cov13_509, cov13_510, cov13_511, cov13_512, cov13_513, cov13_514, cov13_515, cov13_516, cov13_517, cov13_518, cov13_519, cov13_520, cov13_521, cov13_522, cov13_523, cov13_524]

end SymPlGH.Paper.Census
