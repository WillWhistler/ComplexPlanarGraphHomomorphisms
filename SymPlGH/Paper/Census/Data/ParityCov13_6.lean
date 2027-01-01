module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_150 : 150 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 150 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_151 : 151 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 151 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_152 : 152 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 152 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_153 : 153 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 153 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_154 : 154 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 154 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_155 : 155 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 155 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_156 : 156 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 156 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_157 : 157 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 157 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_158 : 158 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 158 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_159 : 159 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 159 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_160 : 160 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 160 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_161 : 161 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 161 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_162 : 162 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 162 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_163 : 163 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 163 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_164 : 164 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 164 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_165 : 165 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 165 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_166 : 166 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 166 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_167 : 167 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 167 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_168 : 168 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 168 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_169 : 169 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 169 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_170 : 170 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 170 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_171 : 171 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 171 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_172 : 172 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 172 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_173 : 173 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 173 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_174 : 174 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 174 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk6 : ∀ i ∈ List.range' 150 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 ∨ i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_150, cov13_151, cov13_152, cov13_153, cov13_154, cov13_155, cov13_156, cov13_157, cov13_158, cov13_159, cov13_160, cov13_161, cov13_162, cov13_163, cov13_164, cov13_165, cov13_166, cov13_167, cov13_168, cov13_169, cov13_170, cov13_171, cov13_172, cov13_173, cov13_174]

end SymPlGH.Paper.Census
