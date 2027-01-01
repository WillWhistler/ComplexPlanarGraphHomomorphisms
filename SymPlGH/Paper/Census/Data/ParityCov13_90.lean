module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2250 : 2250 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2250 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2251 : 2251 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2251 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2252 : 2252 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2252 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2253 : 2253 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2253 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 127 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2254 : 2254 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2254 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2255 : 2255 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2255 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2256 : 2256 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2256 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2257 : 2257 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2257 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2258 : 2258 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2258 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2259 : 2259 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2259 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2260 : 2260 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2260 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2261 : 2261 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2261 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2262 : 2262 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2262 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2263 : 2263 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2263 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2264 : 2264 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2264 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2265 : 2265 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2265 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2266 : 2266 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2266 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2267 : 2267 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2267 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2268 : 2268 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2268 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2269 : 2269 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2269 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2270 : 2270 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2270 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2271 : 2271 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2271 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2272 : 2272 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2272 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2273 : 2273 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2273 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2274 : 2274 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2274 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk90 : ∀ i ∈ List.range' 2250 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2250 ∨ i = 2251 ∨ i = 2252 ∨ i = 2253 ∨ i = 2254 ∨ i = 2255 ∨ i = 2256 ∨ i = 2257 ∨ i = 2258 ∨ i = 2259 ∨ i = 2260 ∨ i = 2261 ∨ i = 2262 ∨ i = 2263 ∨ i = 2264 ∨ i = 2265 ∨ i = 2266 ∨ i = 2267 ∨ i = 2268 ∨ i = 2269 ∨ i = 2270 ∨ i = 2271 ∨ i = 2272 ∨ i = 2273 ∨ i = 2274 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2250, cov13_2251, cov13_2252, cov13_2253, cov13_2254, cov13_2255, cov13_2256, cov13_2257, cov13_2258, cov13_2259, cov13_2260, cov13_2261, cov13_2262, cov13_2263, cov13_2264, cov13_2265, cov13_2266, cov13_2267, cov13_2268, cov13_2269, cov13_2270, cov13_2271, cov13_2272, cov13_2273, cov13_2274]

end SymPlGH.Paper.Census
