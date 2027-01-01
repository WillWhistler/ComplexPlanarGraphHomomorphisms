module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2300 : 2300 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2300 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2301 : 2301 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2301 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2302 : 2302 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2302 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2303 : 2303 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2303 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2304 : 2304 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2304 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2305 : 2305 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2305 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2306 : 2306 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2306 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2307 : 2307 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2307 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2308 : 2308 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2308 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2309 : 2309 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2309 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2310 : 2310 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2310 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2311 : 2311 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2311 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_61.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub61 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2312 : 2312 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2312 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2313 : 2313 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2313 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2314 : 2314 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2314 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2315 : 2315 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2315 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2316 : 2316 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2316 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2317 : 2317 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2317 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2318 : 2318 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2318 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2319 : 2319 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2319 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2320 : 2320 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2320 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2321 : 2321 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2321 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2322 : 2322 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2322 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2323 : 2323 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2323 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2324 : 2324 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2324 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk92 : ∀ i ∈ List.range' 2300 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2300 ∨ i = 2301 ∨ i = 2302 ∨ i = 2303 ∨ i = 2304 ∨ i = 2305 ∨ i = 2306 ∨ i = 2307 ∨ i = 2308 ∨ i = 2309 ∨ i = 2310 ∨ i = 2311 ∨ i = 2312 ∨ i = 2313 ∨ i = 2314 ∨ i = 2315 ∨ i = 2316 ∨ i = 2317 ∨ i = 2318 ∨ i = 2319 ∨ i = 2320 ∨ i = 2321 ∨ i = 2322 ∨ i = 2323 ∨ i = 2324 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2300, cov13_2301, cov13_2302, cov13_2303, cov13_2304, cov13_2305, cov13_2306, cov13_2307, cov13_2308, cov13_2309, cov13_2310, cov13_2311, cov13_2312, cov13_2313, cov13_2314, cov13_2315, cov13_2316, cov13_2317, cov13_2318, cov13_2319, cov13_2320, cov13_2321, cov13_2322, cov13_2323, cov13_2324]

end SymPlGH.Paper.Census
