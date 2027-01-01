module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4150 : 4150 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4150 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 71 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4151 : 4151 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4151 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4152 : 4152 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4152 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 210 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4153 : 4153 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4153 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4154 : 4154 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4154 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4155 : 4155 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4155 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4156 : 4156 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4156 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4157 : 4157 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4157 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4158 : 4158 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4158 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4159 : 4159 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4159 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 79 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4160 : 4160 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4160 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4161 : 4161 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4161 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4162 : 4162 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4162 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4163 : 4163 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4163 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4164 : 4164 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4164 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 84 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4165 : 4165 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4165 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4166 : 4166 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4166 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4167 : 4167 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4167 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4168 : 4168 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4168 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4169 : 4169 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4169 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4170 : 4170 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4170 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4171 : 4171 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4171 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4172 : 4172 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4172 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4173 : 4173 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4173 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4174 : 4174 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4174 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk166 : ∀ i ∈ List.range' 4150 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4150 ∨ i = 4151 ∨ i = 4152 ∨ i = 4153 ∨ i = 4154 ∨ i = 4155 ∨ i = 4156 ∨ i = 4157 ∨ i = 4158 ∨ i = 4159 ∨ i = 4160 ∨ i = 4161 ∨ i = 4162 ∨ i = 4163 ∨ i = 4164 ∨ i = 4165 ∨ i = 4166 ∨ i = 4167 ∨ i = 4168 ∨ i = 4169 ∨ i = 4170 ∨ i = 4171 ∨ i = 4172 ∨ i = 4173 ∨ i = 4174 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4150, cov13_4151, cov13_4152, cov13_4153, cov13_4154, cov13_4155, cov13_4156, cov13_4157, cov13_4158, cov13_4159, cov13_4160, cov13_4161, cov13_4162, cov13_4163, cov13_4164, cov13_4165, cov13_4166, cov13_4167, cov13_4168, cov13_4169, cov13_4170, cov13_4171, cov13_4172, cov13_4173, cov13_4174]

end SymPlGH.Paper.Census
