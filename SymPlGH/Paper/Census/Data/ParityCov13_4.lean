module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_100 : 100 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 100 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_101 : 101 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 101 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_102 : 102 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 102 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_103 : 103 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 103 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_104 : 104 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 104 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_105 : 105 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 105 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_106 : 106 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 106 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_107 : 107 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 107 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_108 : 108 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 108 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_109 : 109 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 109 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_110 : 110 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 110 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_111 : 111 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 111 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_112 : 112 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 112 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_113 : 113 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 113 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_114 : 114 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 114 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_115 : 115 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 115 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_116 : 116 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 116 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_117 : 117 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 117 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_118 : 118 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 118 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_119 : 119 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 119 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_120 : 120 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 120 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_121 : 121 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 121 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_122 : 122 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 122 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 179 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_123 : 123 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 123 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_124 : 124 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 124 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk4 : ∀ i ∈ List.range' 100 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 ∨ i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_100, cov13_101, cov13_102, cov13_103, cov13_104, cov13_105, cov13_106, cov13_107, cov13_108, cov13_109, cov13_110, cov13_111, cov13_112, cov13_113, cov13_114, cov13_115, cov13_116, cov13_117, cov13_118, cov13_119, cov13_120, cov13_121, cov13_122, cov13_123, cov13_124]

end SymPlGH.Paper.Census
