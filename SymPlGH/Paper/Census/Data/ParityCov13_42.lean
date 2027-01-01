module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1050 : 1050 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1050 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1051 : 1051 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1051 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1052 : 1052 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1052 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1053 : 1053 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1053 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1054 : 1054 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1054 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 178 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1055 : 1055 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1055 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1056 : 1056 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1056 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1057 : 1057 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1057 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1058 : 1058 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1058 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1059 : 1059 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1059 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1060 : 1060 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1060 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1061 : 1061 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1061 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1062 : 1062 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1062 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 1 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1063 : 1063 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1063 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1064 : 1064 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1064 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1065 : 1065 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1065 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1066 : 1066 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1066 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1067 : 1067 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1067 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1068 : 1068 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1068 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1069 : 1069 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1069 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1070 : 1070 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1070 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1071 : 1071 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1071 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1072 : 1072 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1072 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1073 : 1073 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1073 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1074 : 1074 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1074 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 63 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk42 : ∀ i ∈ List.range' 1050 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1050 ∨ i = 1051 ∨ i = 1052 ∨ i = 1053 ∨ i = 1054 ∨ i = 1055 ∨ i = 1056 ∨ i = 1057 ∨ i = 1058 ∨ i = 1059 ∨ i = 1060 ∨ i = 1061 ∨ i = 1062 ∨ i = 1063 ∨ i = 1064 ∨ i = 1065 ∨ i = 1066 ∨ i = 1067 ∨ i = 1068 ∨ i = 1069 ∨ i = 1070 ∨ i = 1071 ∨ i = 1072 ∨ i = 1073 ∨ i = 1074 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1050, cov13_1051, cov13_1052, cov13_1053, cov13_1054, cov13_1055, cov13_1056, cov13_1057, cov13_1058, cov13_1059, cov13_1060, cov13_1061, cov13_1062, cov13_1063, cov13_1064, cov13_1065, cov13_1066, cov13_1067, cov13_1068, cov13_1069, cov13_1070, cov13_1071, cov13_1072, cov13_1073, cov13_1074]

end SymPlGH.Paper.Census
