module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_175 : 175 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 175 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_176 : 176 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 176 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_177 : 177 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 177 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_178 : 178 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 178 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_179 : 179 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 179 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_180 : 180 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 180 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_181 : 181 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 181 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_182 : 182 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 182 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_183 : 183 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 183 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_184 : 184 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 184 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_185 : 185 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 185 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_186 : 186 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 186 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_187 : 187 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 187 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_188 : 188 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 188 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_189 : 189 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 189 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_190 : 190 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 190 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_191 : 191 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 191 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_192 : 192 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 192 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_193 : 193 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 193 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_194 : 194 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 194 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_195 : 195 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 195 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 88 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_196 : 196 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 196 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 63 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_197 : 197 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 197 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_198 : 198 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 198 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_199 : 199 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 199 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk7 : ∀ i ∈ List.range' 175 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 175 ∨ i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 ∨ i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 ∨ i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_175, cov13_176, cov13_177, cov13_178, cov13_179, cov13_180, cov13_181, cov13_182, cov13_183, cov13_184, cov13_185, cov13_186, cov13_187, cov13_188, cov13_189, cov13_190, cov13_191, cov13_192, cov13_193, cov13_194, cov13_195, cov13_196, cov13_197, cov13_198, cov13_199]

end SymPlGH.Paper.Census
