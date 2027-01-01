module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1200 : 1200 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1200 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1201 : 1201 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1201 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1202 : 1202 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1202 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1203 : 1203 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1203 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1204 : 1204 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1204 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 138 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1205 : 1205 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1205 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1206 : 1206 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1206 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1207 : 1207 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1207 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1208 : 1208 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1208 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1209 : 1209 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1209 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1210 : 1210 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1210 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1211 : 1211 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1211 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1212 : 1212 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1212 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1213 : 1213 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1213 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1214 : 1214 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1214 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1215 : 1215 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1215 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1216 : 1216 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1216 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1217 : 1217 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1217 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1218 : 1218 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1218 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1219 : 1219 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1219 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1220 : 1220 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1220 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1221 : 1221 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1221 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 216 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1222 : 1222 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1222 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1223 : 1223 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1223 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1224 : 1224 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1224 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk48 : ∀ i ∈ List.range' 1200 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1200 ∨ i = 1201 ∨ i = 1202 ∨ i = 1203 ∨ i = 1204 ∨ i = 1205 ∨ i = 1206 ∨ i = 1207 ∨ i = 1208 ∨ i = 1209 ∨ i = 1210 ∨ i = 1211 ∨ i = 1212 ∨ i = 1213 ∨ i = 1214 ∨ i = 1215 ∨ i = 1216 ∨ i = 1217 ∨ i = 1218 ∨ i = 1219 ∨ i = 1220 ∨ i = 1221 ∨ i = 1222 ∨ i = 1223 ∨ i = 1224 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1200, cov13_1201, cov13_1202, cov13_1203, cov13_1204, cov13_1205, cov13_1206, cov13_1207, cov13_1208, cov13_1209, cov13_1210, cov13_1211, cov13_1212, cov13_1213, cov13_1214, cov13_1215, cov13_1216, cov13_1217, cov13_1218, cov13_1219, cov13_1220, cov13_1221, cov13_1222, cov13_1223, cov13_1224]

end SymPlGH.Paper.Census
