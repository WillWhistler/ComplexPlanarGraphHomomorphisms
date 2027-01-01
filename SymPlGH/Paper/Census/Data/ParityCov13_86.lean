module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_2150 : 2150 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2150 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 221 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2151 : 2151 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2151 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2152 : 2152 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2152 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2153 : 2153 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2153 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2154 : 2154 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2154 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 37 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2155 : 2155 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2155 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2156 : 2156 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2156 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2157 : 2157 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2157 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2158 : 2158 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2158 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2159 : 2159 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2159 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2160 : 2160 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2160 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2161 : 2161 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2161 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2162 : 2162 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2162 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2163 : 2163 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2163 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2164 : 2164 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2164 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2165 : 2165 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2165 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2166 : 2166 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2166 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2167 : 2167 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2167 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2168 : 2168 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2168 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 134 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2169 : 2169 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2169 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2170 : 2170 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2170 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_2171 : 2171 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2171 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 138 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2172 : 2172 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2172 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2173 : 2173 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2173 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_2174 : 2174 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 2174 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 164 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk86 : ∀ i ∈ List.range' 2150 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 2150 ∨ i = 2151 ∨ i = 2152 ∨ i = 2153 ∨ i = 2154 ∨ i = 2155 ∨ i = 2156 ∨ i = 2157 ∨ i = 2158 ∨ i = 2159 ∨ i = 2160 ∨ i = 2161 ∨ i = 2162 ∨ i = 2163 ∨ i = 2164 ∨ i = 2165 ∨ i = 2166 ∨ i = 2167 ∨ i = 2168 ∨ i = 2169 ∨ i = 2170 ∨ i = 2171 ∨ i = 2172 ∨ i = 2173 ∨ i = 2174 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_2150, cov13_2151, cov13_2152, cov13_2153, cov13_2154, cov13_2155, cov13_2156, cov13_2157, cov13_2158, cov13_2159, cov13_2160, cov13_2161, cov13_2162, cov13_2163, cov13_2164, cov13_2165, cov13_2166, cov13_2167, cov13_2168, cov13_2169, cov13_2170, cov13_2171, cov13_2172, cov13_2173, cov13_2174]

end SymPlGH.Paper.Census
