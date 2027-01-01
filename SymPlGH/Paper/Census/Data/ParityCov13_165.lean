module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4125 : 4125 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4125 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4126 : 4126 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4126 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4127 : 4127 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4127 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4128 : 4128 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4128 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 47 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4129 : 4129 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4129 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4130 : 4130 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4130 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4131 : 4131 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4131 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4132 : 4132 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4132 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4133 : 4133 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4133 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 67 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4134 : 4134 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4134 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 25 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4135 : 4135 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4135 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4136 : 4136 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4136 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4137 : 4137 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4137 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4138 : 4138 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4138 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4139 : 4139 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4139 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4140 : 4140 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4140 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4141 : 4141 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4141 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4142 : 4142 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4142 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4143 : 4143 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4143 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4144 : 4144 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4144 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4145 : 4145 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4145 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4146 : 4146 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4146 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4147 : 4147 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4147 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4148 : 4148 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4148 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4149 : 4149 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4149 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk165 : ∀ i ∈ List.range' 4125 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4125 ∨ i = 4126 ∨ i = 4127 ∨ i = 4128 ∨ i = 4129 ∨ i = 4130 ∨ i = 4131 ∨ i = 4132 ∨ i = 4133 ∨ i = 4134 ∨ i = 4135 ∨ i = 4136 ∨ i = 4137 ∨ i = 4138 ∨ i = 4139 ∨ i = 4140 ∨ i = 4141 ∨ i = 4142 ∨ i = 4143 ∨ i = 4144 ∨ i = 4145 ∨ i = 4146 ∨ i = 4147 ∨ i = 4148 ∨ i = 4149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4125, cov13_4126, cov13_4127, cov13_4128, cov13_4129, cov13_4130, cov13_4131, cov13_4132, cov13_4133, cov13_4134, cov13_4135, cov13_4136, cov13_4137, cov13_4138, cov13_4139, cov13_4140, cov13_4141, cov13_4142, cov13_4143, cov13_4144, cov13_4145, cov13_4146, cov13_4147, cov13_4148, cov13_4149]

end SymPlGH.Paper.Census
