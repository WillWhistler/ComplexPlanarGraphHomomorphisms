module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_50 : 50 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 50 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_51 : 51 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 51 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_52 : 52 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 52 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_53 : 53 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 53 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_54 : 54 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 54 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_55 : 55 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 55 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 234 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_56 : 56 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 56 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_57 : 57 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 57 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_58 : 58 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 58 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_59 : 59 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 59 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_60 : 60 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 60 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_61 : 61 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 61 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_62 : 62 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 62 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_63 : 63 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 63 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_64 : 64 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 64 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_65 : 65 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 65 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_66 : 66 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 66 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_67 : 67 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 67 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_68 : 68 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 68 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_69 : 69 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 69 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_70 : 70 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 70 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_71 : 71 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 71 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_72 : 72 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 72 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_73 : 73 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 73 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_74 : 74 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 74 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk2 : ∀ i ∈ List.range' 50 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_50, cov13_51, cov13_52, cov13_53, cov13_54, cov13_55, cov13_56, cov13_57, cov13_58, cov13_59, cov13_60, cov13_61, cov13_62, cov13_63, cov13_64, cov13_65, cov13_66, cov13_67, cov13_68, cov13_69, cov13_70, cov13_71, cov13_72, cov13_73, cov13_74]

end SymPlGH.Paper.Census
