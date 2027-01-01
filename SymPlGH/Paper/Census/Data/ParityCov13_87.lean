module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2175 : 2175 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2175 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2176 : 2176 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2176 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2177 : 2177 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2177 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2178 : 2178 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2178 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2179 : 2179 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2179 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2180 : 2180 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2180 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2181 : 2181 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2181 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2182 : 2182 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2182 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2183 : 2183 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2183 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2184 : 2184 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2184 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2185 : 2185 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2185 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2186 : 2186 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2186 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2187 : 2187 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2187 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2188 : 2188 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2188 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 179 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2189 : 2189 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2189 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2190 : 2190 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2190 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2191 : 2191 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2191 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2192 : 2192 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2192 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 29 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2193 : 2193 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2193 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2194 : 2194 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2194 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2195 : 2195 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2195 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2196 : 2196 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2196 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2197 : 2197 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2197 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2198 : 2198 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2198 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2199 : 2199 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2199 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk87 : ∀ i ∈ List.range' 2175 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2175 ∨ i = 2176 ∨ i = 2177 ∨ i = 2178 ∨ i = 2179 ∨ i = 2180 ∨ i = 2181 ∨ i = 2182 ∨ i = 2183 ∨ i = 2184 ∨ i = 2185 ∨ i = 2186 ∨ i = 2187 ∨ i = 2188 ∨ i = 2189 ∨ i = 2190 ∨ i = 2191 ∨ i = 2192 ∨ i = 2193 ∨ i = 2194 ∨ i = 2195 ∨ i = 2196 ∨ i = 2197 ∨ i = 2198 ∨ i = 2199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2175, cov13_2176, cov13_2177, cov13_2178, cov13_2179, cov13_2180, cov13_2181, cov13_2182, cov13_2183, cov13_2184, cov13_2185, cov13_2186, cov13_2187, cov13_2188, cov13_2189, cov13_2190, cov13_2191, cov13_2192, cov13_2193, cov13_2194, cov13_2195, cov13_2196, cov13_2197, cov13_2198, cov13_2199]

end SymPlGH.Paper.Census
