module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4025 : 4025 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4025 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4026 : 4026 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4026 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4027 : 4027 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4027 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4028 : 4028 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4028 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4029 : 4029 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4029 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4030 : 4030 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4030 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4031 : 4031 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4031 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 179 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4032 : 4032 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4032 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4033 : 4033 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4033 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4034 : 4034 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4034 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4035 : 4035 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4035 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4036 : 4036 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4036 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 20 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4037 : 4037 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4037 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 181 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4038 : 4038 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4038 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4039 : 4039 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4039 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4040 : 4040 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4040 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4041 : 4041 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4041 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 80 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4042 : 4042 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4042 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4043 : 4043 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4043 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4044 : 4044 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4044 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4045 : 4045 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4045 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4046 : 4046 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4046 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4047 : 4047 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4047 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4048 : 4048 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4048 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4049 : 4049 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4049 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk161 : ∀ i ∈ List.range' 4025 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4025 ∨ i = 4026 ∨ i = 4027 ∨ i = 4028 ∨ i = 4029 ∨ i = 4030 ∨ i = 4031 ∨ i = 4032 ∨ i = 4033 ∨ i = 4034 ∨ i = 4035 ∨ i = 4036 ∨ i = 4037 ∨ i = 4038 ∨ i = 4039 ∨ i = 4040 ∨ i = 4041 ∨ i = 4042 ∨ i = 4043 ∨ i = 4044 ∨ i = 4045 ∨ i = 4046 ∨ i = 4047 ∨ i = 4048 ∨ i = 4049 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4025, cov13_4026, cov13_4027, cov13_4028, cov13_4029, cov13_4030, cov13_4031, cov13_4032, cov13_4033, cov13_4034, cov13_4035, cov13_4036, cov13_4037, cov13_4038, cov13_4039, cov13_4040, cov13_4041, cov13_4042, cov13_4043, cov13_4044, cov13_4045, cov13_4046, cov13_4047, cov13_4048, cov13_4049]

end SymPlGH.Paper.Census
