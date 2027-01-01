module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_300 : 300 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 300 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_301 : 301 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 301 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_302 : 302 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 302 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_303 : 303 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 303 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_304 : 304 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 304 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_305 : 305 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 305 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_306 : 306 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 306 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_307 : 307 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 307 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 77 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_308 : 308 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 308 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_309 : 309 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 309 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_310 : 310 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 310 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 181 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_311 : 311 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 311 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_312 : 312 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 312 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_313 : 313 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 313 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_314 : 314 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 314 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_315 : 315 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 315 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_316 : 316 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 316 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_317 : 317 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 317 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_318 : 318 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 318 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_319 : 319 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 319 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_320 : 320 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 320 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_321 : 321 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 321 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_322 : 322 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 322 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_323 : 323 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 323 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_324 : 324 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 324 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk12 : ∀ i ∈ List.range' 300 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 ∨ i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 ∨ i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 ∨ i = 314 ∨ i = 315 ∨ i = 316 ∨ i = 317 ∨ i = 318 ∨ i = 319 ∨ i = 320 ∨ i = 321 ∨ i = 322 ∨ i = 323 ∨ i = 324 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_300, cov13_301, cov13_302, cov13_303, cov13_304, cov13_305, cov13_306, cov13_307, cov13_308, cov13_309, cov13_310, cov13_311, cov13_312, cov13_313, cov13_314, cov13_315, cov13_316, cov13_317, cov13_318, cov13_319, cov13_320, cov13_321, cov13_322, cov13_323, cov13_324]

end SymPlGH.Paper.Census
