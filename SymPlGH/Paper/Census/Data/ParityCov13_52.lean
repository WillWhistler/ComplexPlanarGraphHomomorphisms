module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1300 : 1300 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1300 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1301 : 1301 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1301 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1302 : 1302 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1302 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1303 : 1303 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1303 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1304 : 1304 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1304 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 64 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1305 : 1305 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1305 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1306 : 1306 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1306 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1307 : 1307 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1307 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 91 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1308 : 1308 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1308 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1309 : 1309 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1309 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 184 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1310 : 1310 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1310 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1311 : 1311 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1311 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 81 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1312 : 1312 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1312 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1313 : 1313 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1313 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1314 : 1314 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1314 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1315 : 1315 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1315 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1316 : 1316 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1316 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1317 : 1317 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1317 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1318 : 1318 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1318 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1319 : 1319 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1319 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 101 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1320 : 1320 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1320 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1321 : 1321 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1321 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1322 : 1322 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1322 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1323 : 1323 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1323 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1324 : 1324 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1324 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk52 : ∀ i ∈ List.range' 1300 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1300 ∨ i = 1301 ∨ i = 1302 ∨ i = 1303 ∨ i = 1304 ∨ i = 1305 ∨ i = 1306 ∨ i = 1307 ∨ i = 1308 ∨ i = 1309 ∨ i = 1310 ∨ i = 1311 ∨ i = 1312 ∨ i = 1313 ∨ i = 1314 ∨ i = 1315 ∨ i = 1316 ∨ i = 1317 ∨ i = 1318 ∨ i = 1319 ∨ i = 1320 ∨ i = 1321 ∨ i = 1322 ∨ i = 1323 ∨ i = 1324 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1300, cov13_1301, cov13_1302, cov13_1303, cov13_1304, cov13_1305, cov13_1306, cov13_1307, cov13_1308, cov13_1309, cov13_1310, cov13_1311, cov13_1312, cov13_1313, cov13_1314, cov13_1315, cov13_1316, cov13_1317, cov13_1318, cov13_1319, cov13_1320, cov13_1321, cov13_1322, cov13_1323, cov13_1324]

end SymPlGH.Paper.Census
