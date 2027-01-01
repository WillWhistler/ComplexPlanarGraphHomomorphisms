module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4100 : 4100 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4100 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4101 : 4101 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4101 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4102 : 4102 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4102 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4103 : 4103 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4103 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4104 : 4104 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4104 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4105 : 4105 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4105 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4106 : 4106 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4106 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4107 : 4107 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4107 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 242 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4108 : 4108 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4108 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4109 : 4109 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4109 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4110 : 4110 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4110 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4111 : 4111 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4111 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 222 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4112 : 4112 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4112 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 69 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4113 : 4113 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4113 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 77 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4114 : 4114 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4114 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4115 : 4115 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4115 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4116 : 4116 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4116 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4117 : 4117 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4117 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4118 : 4118 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4118 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4119 : 4119 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4119 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4120 : 4120 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4120 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4121 : 4121 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4121 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4122 : 4122 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4122 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4123 : 4123 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4123 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4124 : 4124 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4124 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk164 : ∀ i ∈ List.range' 4100 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4100 ∨ i = 4101 ∨ i = 4102 ∨ i = 4103 ∨ i = 4104 ∨ i = 4105 ∨ i = 4106 ∨ i = 4107 ∨ i = 4108 ∨ i = 4109 ∨ i = 4110 ∨ i = 4111 ∨ i = 4112 ∨ i = 4113 ∨ i = 4114 ∨ i = 4115 ∨ i = 4116 ∨ i = 4117 ∨ i = 4118 ∨ i = 4119 ∨ i = 4120 ∨ i = 4121 ∨ i = 4122 ∨ i = 4123 ∨ i = 4124 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4100, cov13_4101, cov13_4102, cov13_4103, cov13_4104, cov13_4105, cov13_4106, cov13_4107, cov13_4108, cov13_4109, cov13_4110, cov13_4111, cov13_4112, cov13_4113, cov13_4114, cov13_4115, cov13_4116, cov13_4117, cov13_4118, cov13_4119, cov13_4120, cov13_4121, cov13_4122, cov13_4123, cov13_4124]

end SymPlGH.Paper.Census
