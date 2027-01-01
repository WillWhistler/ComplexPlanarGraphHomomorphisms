module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1150 : 1150 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1150 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1151 : 1151 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1151 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1152 : 1152 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1152 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1153 : 1153 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1153 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 138 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1154 : 1154 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1154 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1155 : 1155 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1155 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 14 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1156 : 1156 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1156 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1157 : 1157 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1157 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1158 : 1158 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1158 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1159 : 1159 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1159 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1160 : 1160 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1160 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1161 : 1161 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1161 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1162 : 1162 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1162 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1163 : 1163 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1163 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 153 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1164 : 1164 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1164 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 248 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1165 : 1165 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1165 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 0 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1166 : 1166 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1166 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1167 : 1167 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1167 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1168 : 1168 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1168 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1169 : 1169 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1169 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1170 : 1170 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1170 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1171 : 1171 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1171 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1172 : 1172 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1172 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1173 : 1173 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1173 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1174 : 1174 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1174 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk46 : ∀ i ∈ List.range' 1150 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1150 ∨ i = 1151 ∨ i = 1152 ∨ i = 1153 ∨ i = 1154 ∨ i = 1155 ∨ i = 1156 ∨ i = 1157 ∨ i = 1158 ∨ i = 1159 ∨ i = 1160 ∨ i = 1161 ∨ i = 1162 ∨ i = 1163 ∨ i = 1164 ∨ i = 1165 ∨ i = 1166 ∨ i = 1167 ∨ i = 1168 ∨ i = 1169 ∨ i = 1170 ∨ i = 1171 ∨ i = 1172 ∨ i = 1173 ∨ i = 1174 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1150, cov13_1151, cov13_1152, cov13_1153, cov13_1154, cov13_1155, cov13_1156, cov13_1157, cov13_1158, cov13_1159, cov13_1160, cov13_1161, cov13_1162, cov13_1163, cov13_1164, cov13_1165, cov13_1166, cov13_1167, cov13_1168, cov13_1169, cov13_1170, cov13_1171, cov13_1172, cov13_1173, cov13_1174]

end SymPlGH.Paper.Census
