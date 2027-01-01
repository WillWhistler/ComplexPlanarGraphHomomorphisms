module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4175 : 4175 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4175 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4176 : 4176 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4176 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4177 : 4177 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4177 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4178 : 4178 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4178 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4179 : 4179 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4179 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4180 : 4180 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4180 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4181 : 4181 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4181 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4182 : 4182 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4182 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4183 : 4183 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4183 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4184 : 4184 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4184 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4185 : 4185 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4185 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4186 : 4186 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4186 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4187 : 4187 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4187 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4188 : 4188 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4188 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4189 : 4189 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4189 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 33 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4190 : 4190 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4190 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4191 : 4191 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4191 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4192 : 4192 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4192 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4193 : 4193 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4193 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4194 : 4194 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4194 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4195 : 4195 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4195 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4196 : 4196 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4196 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4197 : 4197 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4197 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4198 : 4198 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4198 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4199 : 4199 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4199 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk167 : ∀ i ∈ List.range' 4175 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4175 ∨ i = 4176 ∨ i = 4177 ∨ i = 4178 ∨ i = 4179 ∨ i = 4180 ∨ i = 4181 ∨ i = 4182 ∨ i = 4183 ∨ i = 4184 ∨ i = 4185 ∨ i = 4186 ∨ i = 4187 ∨ i = 4188 ∨ i = 4189 ∨ i = 4190 ∨ i = 4191 ∨ i = 4192 ∨ i = 4193 ∨ i = 4194 ∨ i = 4195 ∨ i = 4196 ∨ i = 4197 ∨ i = 4198 ∨ i = 4199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4175, cov13_4176, cov13_4177, cov13_4178, cov13_4179, cov13_4180, cov13_4181, cov13_4182, cov13_4183, cov13_4184, cov13_4185, cov13_4186, cov13_4187, cov13_4188, cov13_4189, cov13_4190, cov13_4191, cov13_4192, cov13_4193, cov13_4194, cov13_4195, cov13_4196, cov13_4197, cov13_4198, cov13_4199]

end SymPlGH.Paper.Census
