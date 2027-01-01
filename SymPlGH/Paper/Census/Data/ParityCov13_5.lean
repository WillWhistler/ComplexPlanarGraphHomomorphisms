module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_125 : 125 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 125 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_126 : 126 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 126 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_127 : 127 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 127 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_128 : 128 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 128 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_129 : 129 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 129 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_130 : 130 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 130 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_131 : 131 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 131 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_132 : 132 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 132 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_133 : 133 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 133 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_134 : 134 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 134 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_135 : 135 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 135 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_136 : 136 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 136 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_137 : 137 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 137 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_138 : 138 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 138 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_139 : 139 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 139 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_140 : 140 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 140 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_141 : 141 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 141 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_142 : 142 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 142 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_143 : 143 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 143 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_144 : 144 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 144 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_145 : 145 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 145 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_146 : 146 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 146 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_147 : 147 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 147 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_148 : 148 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 148 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_149 : 149 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 149 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk5 : ∀ i ∈ List.range' 125 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 125 ∨ i = 126 ∨ i = 127 ∨ i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 ∨ i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_125, cov13_126, cov13_127, cov13_128, cov13_129, cov13_130, cov13_131, cov13_132, cov13_133, cov13_134, cov13_135, cov13_136, cov13_137, cov13_138, cov13_139, cov13_140, cov13_141, cov13_142, cov13_143, cov13_144, cov13_145, cov13_146, cov13_147, cov13_148, cov13_149]

end SymPlGH.Paper.Census
