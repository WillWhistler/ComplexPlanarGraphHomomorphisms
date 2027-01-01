module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4075 : 4075 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4075 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4076 : 4076 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4076 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4077 : 4077 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4077 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4078 : 4078 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4078 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4079 : 4079 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4079 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 150 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4080 : 4080 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4080 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4081 : 4081 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4081 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4082 : 4082 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4082 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4083 : 4083 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4083 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4084 : 4084 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4084 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4085 : 4085 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4085 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4086 : 4086 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4086 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4087 : 4087 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4087 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4088 : 4088 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4088 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4089 : 4089 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4089 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4090 : 4090 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4090 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4091 : 4091 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4091 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4092 : 4092 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4092 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4093 : 4093 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4093 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 106 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4094 : 4094 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4094 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4095 : 4095 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4095 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4096 : 4096 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4096 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4097 : 4097 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4097 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4098 : 4098 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4098 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4099 : 4099 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4099 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk163 : ∀ i ∈ List.range' 4075 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4075 ∨ i = 4076 ∨ i = 4077 ∨ i = 4078 ∨ i = 4079 ∨ i = 4080 ∨ i = 4081 ∨ i = 4082 ∨ i = 4083 ∨ i = 4084 ∨ i = 4085 ∨ i = 4086 ∨ i = 4087 ∨ i = 4088 ∨ i = 4089 ∨ i = 4090 ∨ i = 4091 ∨ i = 4092 ∨ i = 4093 ∨ i = 4094 ∨ i = 4095 ∨ i = 4096 ∨ i = 4097 ∨ i = 4098 ∨ i = 4099 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4075, cov13_4076, cov13_4077, cov13_4078, cov13_4079, cov13_4080, cov13_4081, cov13_4082, cov13_4083, cov13_4084, cov13_4085, cov13_4086, cov13_4087, cov13_4088, cov13_4089, cov13_4090, cov13_4091, cov13_4092, cov13_4093, cov13_4094, cov13_4095, cov13_4096, cov13_4097, cov13_4098, cov13_4099]

end SymPlGH.Paper.Census
