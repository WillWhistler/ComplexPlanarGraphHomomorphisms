module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2225 : 2225 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2225 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2226 : 2226 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2226 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2227 : 2227 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2227 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2228 : 2228 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2228 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2229 : 2229 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2229 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2230 : 2230 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2230 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2231 : 2231 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2231 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2232 : 2232 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2232 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2233 : 2233 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2233 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2234 : 2234 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2234 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2235 : 2235 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2235 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2236 : 2236 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2236 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2237 : 2237 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2237 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2238 : 2238 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2238 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2239 : 2239 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2239 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2240 : 2240 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2240 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2241 : 2241 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2241 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2242 : 2242 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2242 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2243 : 2243 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2243 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2244 : 2244 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2244 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2245 : 2245 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2245 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2246 : 2246 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2246 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 105 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2247 : 2247 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2247 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2248 : 2248 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2248 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2249 : 2249 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2249 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk89 : ∀ i ∈ List.range' 2225 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2225 ∨ i = 2226 ∨ i = 2227 ∨ i = 2228 ∨ i = 2229 ∨ i = 2230 ∨ i = 2231 ∨ i = 2232 ∨ i = 2233 ∨ i = 2234 ∨ i = 2235 ∨ i = 2236 ∨ i = 2237 ∨ i = 2238 ∨ i = 2239 ∨ i = 2240 ∨ i = 2241 ∨ i = 2242 ∨ i = 2243 ∨ i = 2244 ∨ i = 2245 ∨ i = 2246 ∨ i = 2247 ∨ i = 2248 ∨ i = 2249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2225, cov13_2226, cov13_2227, cov13_2228, cov13_2229, cov13_2230, cov13_2231, cov13_2232, cov13_2233, cov13_2234, cov13_2235, cov13_2236, cov13_2237, cov13_2238, cov13_2239, cov13_2240, cov13_2241, cov13_2242, cov13_2243, cov13_2244, cov13_2245, cov13_2246, cov13_2247, cov13_2248, cov13_2249]

end SymPlGH.Paper.Census
