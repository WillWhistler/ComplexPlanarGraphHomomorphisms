module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1075 : 1075 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1075 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1076 : 1076 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1076 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1077 : 1077 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1077 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1078 : 1078 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1078 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1079 : 1079 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1079 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1080 : 1080 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1080 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1081 : 1081 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1081 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 23 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1082 : 1082 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1082 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 179 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1083 : 1083 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1083 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1084 : 1084 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1084 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1085 : 1085 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1085 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1086 : 1086 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1086 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1087 : 1087 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1087 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1088 : 1088 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1088 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1089 : 1089 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1089 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1090 : 1090 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1090 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1091 : 1091 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1091 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 92 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1092 : 1092 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1092 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1093 : 1093 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1093 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1094 : 1094 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1094 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1095 : 1095 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1095 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1096 : 1096 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1096 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1097 : 1097 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1097 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1098 : 1098 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1098 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1099 : 1099 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1099 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk43 : ∀ i ∈ List.range' 1075 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1075 ∨ i = 1076 ∨ i = 1077 ∨ i = 1078 ∨ i = 1079 ∨ i = 1080 ∨ i = 1081 ∨ i = 1082 ∨ i = 1083 ∨ i = 1084 ∨ i = 1085 ∨ i = 1086 ∨ i = 1087 ∨ i = 1088 ∨ i = 1089 ∨ i = 1090 ∨ i = 1091 ∨ i = 1092 ∨ i = 1093 ∨ i = 1094 ∨ i = 1095 ∨ i = 1096 ∨ i = 1097 ∨ i = 1098 ∨ i = 1099 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1075, cov13_1076, cov13_1077, cov13_1078, cov13_1079, cov13_1080, cov13_1081, cov13_1082, cov13_1083, cov13_1084, cov13_1085, cov13_1086, cov13_1087, cov13_1088, cov13_1089, cov13_1090, cov13_1091, cov13_1092, cov13_1093, cov13_1094, cov13_1095, cov13_1096, cov13_1097, cov13_1098, cov13_1099]

end SymPlGH.Paper.Census
