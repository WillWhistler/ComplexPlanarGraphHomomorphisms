module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1225 : 1225 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1225 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1226 : 1226 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1226 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1227 : 1227 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1227 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1228 : 1228 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1228 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 105 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1229 : 1229 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1229 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1230 : 1230 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1230 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 143 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1231 : 1231 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1231 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1232 : 1232 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1232 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1233 : 1233 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1233 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 76 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1234 : 1234 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1234 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 53 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1235 : 1235 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1235 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1236 : 1236 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1236 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1237 : 1237 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1237 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1238 : 1238 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1238 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 170 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1239 : 1239 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1239 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1240 : 1240 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1240 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1241 : 1241 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1241 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1242 : 1242 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1242 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1243 : 1243 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1243 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1244 : 1244 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1244 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1245 : 1245 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1245 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1246 : 1246 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1246 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 5 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1247 : 1247 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1247 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1248 : 1248 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1248 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1249 : 1249 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1249 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk49 : ∀ i ∈ List.range' 1225 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1225 ∨ i = 1226 ∨ i = 1227 ∨ i = 1228 ∨ i = 1229 ∨ i = 1230 ∨ i = 1231 ∨ i = 1232 ∨ i = 1233 ∨ i = 1234 ∨ i = 1235 ∨ i = 1236 ∨ i = 1237 ∨ i = 1238 ∨ i = 1239 ∨ i = 1240 ∨ i = 1241 ∨ i = 1242 ∨ i = 1243 ∨ i = 1244 ∨ i = 1245 ∨ i = 1246 ∨ i = 1247 ∨ i = 1248 ∨ i = 1249 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1225, cov13_1226, cov13_1227, cov13_1228, cov13_1229, cov13_1230, cov13_1231, cov13_1232, cov13_1233, cov13_1234, cov13_1235, cov13_1236, cov13_1237, cov13_1238, cov13_1239, cov13_1240, cov13_1241, cov13_1242, cov13_1243, cov13_1244, cov13_1245, cov13_1246, cov13_1247, cov13_1248, cov13_1249]

end SymPlGH.Paper.Census
