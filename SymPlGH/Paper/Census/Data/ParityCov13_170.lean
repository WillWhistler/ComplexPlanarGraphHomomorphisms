module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4250 : 4250 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4250 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4251 : 4251 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4251 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4252 : 4252 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4252 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4253 : 4253 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4253 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4254 : 4254 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4254 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4255 : 4255 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4255 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 237 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4256 : 4256 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4256 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4257 : 4257 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4257 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4258 : 4258 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4258 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4259 : 4259 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4259 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4260 : 4260 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4260 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4261 : 4261 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4261 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4262 : 4262 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4262 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4263 : 4263 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4263 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4264 : 4264 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4264 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4265 : 4265 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4265 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4266 : 4266 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4266 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4267 : 4267 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4267 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4268 : 4268 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4268 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 28 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4269 : 4269 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4269 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4270 : 4270 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4270 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4271 : 4271 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4271 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4272 : 4272 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4272 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4273 : 4273 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4273 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4274 : 4274 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4274 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk170 : ∀ i ∈ List.range' 4250 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4250 ∨ i = 4251 ∨ i = 4252 ∨ i = 4253 ∨ i = 4254 ∨ i = 4255 ∨ i = 4256 ∨ i = 4257 ∨ i = 4258 ∨ i = 4259 ∨ i = 4260 ∨ i = 4261 ∨ i = 4262 ∨ i = 4263 ∨ i = 4264 ∨ i = 4265 ∨ i = 4266 ∨ i = 4267 ∨ i = 4268 ∨ i = 4269 ∨ i = 4270 ∨ i = 4271 ∨ i = 4272 ∨ i = 4273 ∨ i = 4274 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4250, cov13_4251, cov13_4252, cov13_4253, cov13_4254, cov13_4255, cov13_4256, cov13_4257, cov13_4258, cov13_4259, cov13_4260, cov13_4261, cov13_4262, cov13_4263, cov13_4264, cov13_4265, cov13_4266, cov13_4267, cov13_4268, cov13_4269, cov13_4270, cov13_4271, cov13_4272, cov13_4273, cov13_4274]

end SymPlGH.Paper.Census
