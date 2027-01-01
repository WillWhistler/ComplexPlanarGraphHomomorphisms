module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_25 : 25 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 25 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_26 : 26 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 26 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_27 : 27 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 27 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_28 : 28 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 28 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_29 : 29 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 29 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_30 : 30 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 30 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_31 : 31 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 31 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_32 : 32 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 32 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_33 : 33 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 33 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_34 : 34 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 34 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_35 : 35 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 35 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_36 : 36 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 36 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_37 : 37 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 37 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_38 : 38 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 38 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_39 : 39 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 39 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_40 : 40 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 40 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_41 : 41 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 41 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_42 : 42 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 42 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_43 : 43 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 43 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 11 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_44 : 44 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 44 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_45 : 45 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 45 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_46 : 46 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 46 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_47 : 47 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 47 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_48 : 48 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 48 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_49 : 49 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 49 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk1 : ∀ i ∈ List.range' 25 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_25, cov13_26, cov13_27, cov13_28, cov13_29, cov13_30, cov13_31, cov13_32, cov13_33, cov13_34, cov13_35, cov13_36, cov13_37, cov13_38, cov13_39, cov13_40, cov13_41, cov13_42, cov13_43, cov13_44, cov13_45, cov13_46, cov13_47, cov13_48, cov13_49]

end SymPlGH.Paper.Census
