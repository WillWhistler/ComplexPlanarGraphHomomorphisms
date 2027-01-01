module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1175 : 1175 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1175 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1176 : 1176 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1176 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1177 : 1177 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1177 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1178 : 1178 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1178 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1179 : 1179 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1179 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 118 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1180 : 1180 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1180 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1181 : 1181 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1181 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1182 : 1182 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1182 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1183 : 1183 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1183 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1184 : 1184 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1184 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1185 : 1185 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1185 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1186 : 1186 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1186 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1187 : 1187 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1187 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1188 : 1188 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1188 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1189 : 1189 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1189 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1190 : 1190 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1190 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1191 : 1191 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1191 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1192 : 1192 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1192 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1193 : 1193 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1193 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1194 : 1194 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1194 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1195 : 1195 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1195 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1196 : 1196 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1196 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1197 : 1197 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1197 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1198 : 1198 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1198 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1199 : 1199 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1199 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk47 : ∀ i ∈ List.range' 1175 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1175 ∨ i = 1176 ∨ i = 1177 ∨ i = 1178 ∨ i = 1179 ∨ i = 1180 ∨ i = 1181 ∨ i = 1182 ∨ i = 1183 ∨ i = 1184 ∨ i = 1185 ∨ i = 1186 ∨ i = 1187 ∨ i = 1188 ∨ i = 1189 ∨ i = 1190 ∨ i = 1191 ∨ i = 1192 ∨ i = 1193 ∨ i = 1194 ∨ i = 1195 ∨ i = 1196 ∨ i = 1197 ∨ i = 1198 ∨ i = 1199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1175, cov13_1176, cov13_1177, cov13_1178, cov13_1179, cov13_1180, cov13_1181, cov13_1182, cov13_1183, cov13_1184, cov13_1185, cov13_1186, cov13_1187, cov13_1188, cov13_1189, cov13_1190, cov13_1191, cov13_1192, cov13_1193, cov13_1194, cov13_1195, cov13_1196, cov13_1197, cov13_1198, cov13_1199]

end SymPlGH.Paper.Census
