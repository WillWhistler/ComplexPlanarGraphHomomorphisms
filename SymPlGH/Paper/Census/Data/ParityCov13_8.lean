module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_200 : 200 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 200 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_201 : 201 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 201 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_202 : 202 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 202 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_203 : 203 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 203 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_204 : 204 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 204 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_205 : 205 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 205 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_206 : 206 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 206 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_207 : 207 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 207 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_208 : 208 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 208 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_209 : 209 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 209 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_210 : 210 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 210 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_211 : 211 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 211 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_212 : 212 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 212 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_213 : 213 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 213 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_214 : 214 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 214 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_215 : 215 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 215 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_216 : 216 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 216 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_217 : 217 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 217 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_218 : 218 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 218 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_219 : 219 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 219 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_220 : 220 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 220 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_221 : 221 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 221 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_222 : 222 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 222 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_223 : 223 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 223 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_224 : 224 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 224 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk8 : ∀ i ∈ List.range' 200 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 ∨ i = 208 ∨ i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 ∨ i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 ∨ i = 224 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_200, cov13_201, cov13_202, cov13_203, cov13_204, cov13_205, cov13_206, cov13_207, cov13_208, cov13_209, cov13_210, cov13_211, cov13_212, cov13_213, cov13_214, cov13_215, cov13_216, cov13_217, cov13_218, cov13_219, cov13_220, cov13_221, cov13_222, cov13_223, cov13_224]

end SymPlGH.Paper.Census
