module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_0 : 0 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 0 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1 : 1 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2 : 2 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 77 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3 : 3 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4 : 4 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_5 : 5 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 5 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_6 : 6 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 6 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_7 : 7 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 7 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_8 : 8 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 8 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_9 : 9 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 9 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_10 : 10 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 10 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_11 : 11 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 11 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_12 : 12 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 12 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_13 : 13 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 13 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_14 : 14 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 14 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_15 : 15 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 15 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_16 : 16 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 16 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_17 : 17 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 17 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_18 : 18 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 18 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_19 : 19 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 19 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_20 : 20 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 20 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_21 : 21 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 21 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_22 : 22 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 22 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_23 : 23 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 23 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_24 : 24 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 24 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 72 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk0 : ∀ i ∈ List.range' 0 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_0, cov13_1, cov13_2, cov13_3, cov13_4, cov13_5, cov13_6, cov13_7, cov13_8, cov13_9, cov13_10, cov13_11, cov13_12, cov13_13, cov13_14, cov13_15, cov13_16, cov13_17, cov13_18, cov13_19, cov13_20, cov13_21, cov13_22, cov13_23, cov13_24]

end SymPlGH.Paper.Census
