module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4050 : 4050 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4050 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4051 : 4051 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4051 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4052 : 4052 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4052 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 63 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4053 : 4053 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4053 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4054 : 4054 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4054 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4055 : 4055 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4055 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 20 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4056 : 4056 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4056 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 210 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4057 : 4057 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4057 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 201 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4058 : 4058 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4058 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4059 : 4059 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4059 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4060 : 4060 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4060 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4061 : 4061 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4061 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4062 : 4062 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4062 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4063 : 4063 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4063 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4064 : 4064 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4064 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4065 : 4065 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4065 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4066 : 4066 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4066 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4067 : 4067 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4067 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4068 : 4068 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4068 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4069 : 4069 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4069 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4070 : 4070 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4070 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4071 : 4071 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4071 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4072 : 4072 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4072 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4073 : 4073 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4073 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4074 : 4074 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4074 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 245 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk162 : ∀ i ∈ List.range' 4050 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4050 ∨ i = 4051 ∨ i = 4052 ∨ i = 4053 ∨ i = 4054 ∨ i = 4055 ∨ i = 4056 ∨ i = 4057 ∨ i = 4058 ∨ i = 4059 ∨ i = 4060 ∨ i = 4061 ∨ i = 4062 ∨ i = 4063 ∨ i = 4064 ∨ i = 4065 ∨ i = 4066 ∨ i = 4067 ∨ i = 4068 ∨ i = 4069 ∨ i = 4070 ∨ i = 4071 ∨ i = 4072 ∨ i = 4073 ∨ i = 4074 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4050, cov13_4051, cov13_4052, cov13_4053, cov13_4054, cov13_4055, cov13_4056, cov13_4057, cov13_4058, cov13_4059, cov13_4060, cov13_4061, cov13_4062, cov13_4063, cov13_4064, cov13_4065, cov13_4066, cov13_4067, cov13_4068, cov13_4069, cov13_4070, cov13_4071, cov13_4072, cov13_4073, cov13_4074]

end SymPlGH.Paper.Census
