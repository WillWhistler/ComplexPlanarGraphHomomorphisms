module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1125 : 1125 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1125 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1126 : 1126 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1126 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1127 : 1127 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1127 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1128 : 1128 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1128 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1129 : 1129 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1129 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 133 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1130 : 1130 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1130 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 3 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1131 : 1131 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1131 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1132 : 1132 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1132 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1133 : 1133 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1133 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1134 : 1134 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1134 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 225 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1135 : 1135 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1135 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1136 : 1136 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1136 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1137 : 1137 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1137 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1138 : 1138 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1138 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1139 : 1139 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1139 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 138 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1140 : 1140 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1140 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1141 : 1141 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1141 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1142 : 1142 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1142 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1143 : 1143 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1143 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1144 : 1144 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1144 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1145 : 1145 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1145 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 186 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1146 : 1146 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1146 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1147 : 1147 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1147 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1148 : 1148 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1148 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1149 : 1149 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1149 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 201 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk45 : ∀ i ∈ List.range' 1125 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1125 ∨ i = 1126 ∨ i = 1127 ∨ i = 1128 ∨ i = 1129 ∨ i = 1130 ∨ i = 1131 ∨ i = 1132 ∨ i = 1133 ∨ i = 1134 ∨ i = 1135 ∨ i = 1136 ∨ i = 1137 ∨ i = 1138 ∨ i = 1139 ∨ i = 1140 ∨ i = 1141 ∨ i = 1142 ∨ i = 1143 ∨ i = 1144 ∨ i = 1145 ∨ i = 1146 ∨ i = 1147 ∨ i = 1148 ∨ i = 1149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1125, cov13_1126, cov13_1127, cov13_1128, cov13_1129, cov13_1130, cov13_1131, cov13_1132, cov13_1133, cov13_1134, cov13_1135, cov13_1136, cov13_1137, cov13_1138, cov13_1139, cov13_1140, cov13_1141, cov13_1142, cov13_1143, cov13_1144, cov13_1145, cov13_1146, cov13_1147, cov13_1148, cov13_1149]

end SymPlGH.Paper.Census
