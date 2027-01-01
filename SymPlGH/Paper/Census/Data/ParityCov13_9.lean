module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_225 : 225 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 225 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_226 : 226 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 226 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_227 : 227 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 227 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_228 : 228 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 228 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_229 : 229 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 229 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_230 : 230 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 230 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_231 : 231 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 231 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_232 : 232 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 232 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_233 : 233 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 233 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_234 : 234 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 234 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_235 : 235 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 235 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_236 : 236 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 236 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_237 : 237 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 237 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_238 : 238 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 238 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_239 : 239 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 239 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_240 : 240 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 240 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_241 : 241 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 241 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_242 : 242 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 242 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 20 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_243 : 243 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 243 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_244 : 244 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 244 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_245 : 245 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 245 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_246 : 246 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 246 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_247 : 247 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 247 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_248 : 248 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 248 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_249 : 249 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 249 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk9 : ∀ i ∈ List.range' 225 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 ∨ i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 ∨ i = 246 ∨ i = 247 ∨ i = 248 ∨ i = 249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_225, cov13_226, cov13_227, cov13_228, cov13_229, cov13_230, cov13_231, cov13_232, cov13_233, cov13_234, cov13_235, cov13_236, cov13_237, cov13_238, cov13_239, cov13_240, cov13_241, cov13_242, cov13_243, cov13_244, cov13_245, cov13_246, cov13_247, cov13_248, cov13_249]

end SymPlGH.Paper.Census
