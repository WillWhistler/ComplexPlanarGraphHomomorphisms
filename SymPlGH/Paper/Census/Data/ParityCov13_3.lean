module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_75 : 75 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 75 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_76 : 76 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 76 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_77 : 77 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 77 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_78 : 78 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 78 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_79 : 79 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 79 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_80 : 80 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 80 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_81 : 81 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 81 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_82 : 82 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 82 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_83 : 83 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 83 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_84 : 84 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 84 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_85 : 85 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 85 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_86 : 86 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 86 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_87 : 87 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 87 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_88 : 88 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 88 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_89 : 89 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 89 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_90 : 90 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 90 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_91 : 91 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 91 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_92 : 92 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 92 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_93 : 93 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 93 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_94 : 94 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 94 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_95 : 95 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 95 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_96 : 96 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 96 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_97 : 97 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 97 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_98 : 98 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 98 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_99 : 99 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 99 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk3 : ∀ i ∈ List.range' 75 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 ∨ i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 ∨ i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_75, cov13_76, cov13_77, cov13_78, cov13_79, cov13_80, cov13_81, cov13_82, cov13_83, cov13_84, cov13_85, cov13_86, cov13_87, cov13_88, cov13_89, cov13_90, cov13_91, cov13_92, cov13_93, cov13_94, cov13_95, cov13_96, cov13_97, cov13_98, cov13_99]

end SymPlGH.Paper.Census
