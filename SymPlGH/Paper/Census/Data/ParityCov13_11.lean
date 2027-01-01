module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_275 : 275 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 275 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_276 : 276 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 276 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_277 : 277 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 277 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_278 : 278 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 278 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_279 : 279 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 279 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_280 : 280 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 280 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_281 : 281 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 281 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_282 : 282 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 282 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 220 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_283 : 283 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 283 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_284 : 284 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 284 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 69 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_285 : 285 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 285 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_286 : 286 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 286 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_287 : 287 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 287 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_288 : 288 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 288 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_289 : 289 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 289 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_290 : 290 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 290 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_291 : 291 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 291 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_292 : 292 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 292 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_293 : 293 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 293 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_294 : 294 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 294 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_295 : 295 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 295 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_296 : 296 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 296 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_297 : 297 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 297 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_298 : 298 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 298 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_299 : 299 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 299 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk11 : ∀ i ∈ List.range' 275 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 ∨ i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 ∨ i = 285 ∨ i = 286 ∨ i = 287 ∨ i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_275, cov13_276, cov13_277, cov13_278, cov13_279, cov13_280, cov13_281, cov13_282, cov13_283, cov13_284, cov13_285, cov13_286, cov13_287, cov13_288, cov13_289, cov13_290, cov13_291, cov13_292, cov13_293, cov13_294, cov13_295, cov13_296, cov13_297, cov13_298, cov13_299]

end SymPlGH.Paper.Census
