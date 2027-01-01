module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_250 : 250 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 250 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_251 : 251 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 251 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_252 : 252 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 252 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_253 : 253 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 253 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_254 : 254 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 254 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_255 : 255 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 255 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_256 : 256 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 256 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_257 : 257 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 257 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_258 : 258 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 258 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_259 : 259 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 259 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_260 : 260 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 260 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_261 : 261 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 261 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_262 : 262 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 262 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_263 : 263 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 263 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_264 : 264 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 264 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_265 : 265 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 265 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_266 : 266 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 266 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_267 : 267 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 267 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_268 : 268 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 268 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_269 : 269 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 269 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_270 : 270 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 270 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_271 : 271 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 271 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_272 : 272 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 272 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_273 : 273 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 273 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_274 : 274 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 274 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk10 : ∀ i ∈ List.range' 250 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 250 ∨ i = 251 ∨ i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 ∨ i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 ∨ i = 264 ∨ i = 265 ∨ i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 ∨ i = 270 ∨ i = 271 ∨ i = 272 ∨ i = 273 ∨ i = 274 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_250, cov13_251, cov13_252, cov13_253, cov13_254, cov13_255, cov13_256, cov13_257, cov13_258, cov13_259, cov13_260, cov13_261, cov13_262, cov13_263, cov13_264, cov13_265, cov13_266, cov13_267, cov13_268, cov13_269, cov13_270, cov13_271, cov13_272, cov13_273, cov13_274]

end SymPlGH.Paper.Census
