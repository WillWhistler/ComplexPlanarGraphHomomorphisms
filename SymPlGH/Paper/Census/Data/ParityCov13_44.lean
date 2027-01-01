module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1100 : 1100 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1100 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1101 : 1101 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1101 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 35 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1102 : 1102 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1102 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1103 : 1103 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1103 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1104 : 1104 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1104 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1105 : 1105 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1105 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1106 : 1106 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1106 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1107 : 1107 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1107 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1108 : 1108 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1108 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1109 : 1109 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1109 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1110 : 1110 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1110 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1111 : 1111 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1111 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1112 : 1112 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1112 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 69 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1113 : 1113 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1113 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1114 : 1114 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1114 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 107 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1115 : 1115 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1115 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1116 : 1116 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1116 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1117 : 1117 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1117 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1118 : 1118 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1118 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 189 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1119 : 1119 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1119 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1120 : 1120 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1120 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1121 : 1121 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1121 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1122 : 1122 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1122 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1123 : 1123 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1123 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1124 : 1124 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1124 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk44 : ∀ i ∈ List.range' 1100 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1100 ∨ i = 1101 ∨ i = 1102 ∨ i = 1103 ∨ i = 1104 ∨ i = 1105 ∨ i = 1106 ∨ i = 1107 ∨ i = 1108 ∨ i = 1109 ∨ i = 1110 ∨ i = 1111 ∨ i = 1112 ∨ i = 1113 ∨ i = 1114 ∨ i = 1115 ∨ i = 1116 ∨ i = 1117 ∨ i = 1118 ∨ i = 1119 ∨ i = 1120 ∨ i = 1121 ∨ i = 1122 ∨ i = 1123 ∨ i = 1124 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1100, cov13_1101, cov13_1102, cov13_1103, cov13_1104, cov13_1105, cov13_1106, cov13_1107, cov13_1108, cov13_1109, cov13_1110, cov13_1111, cov13_1112, cov13_1113, cov13_1114, cov13_1115, cov13_1116, cov13_1117, cov13_1118, cov13_1119, cov13_1120, cov13_1121, cov13_1122, cov13_1123, cov13_1124]

end SymPlGH.Paper.Census
