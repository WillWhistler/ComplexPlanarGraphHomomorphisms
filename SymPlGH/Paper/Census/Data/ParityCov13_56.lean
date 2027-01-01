module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1400 : 1400 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1400 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 20 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1401 : 1401 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1401 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1402 : 1402 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1402 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1403 : 1403 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1403 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 231 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1404 : 1404 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1404 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1405 : 1405 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1405 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1406 : 1406 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1406 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 99 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1407 : 1407 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1407 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1408 : 1408 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1408 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1409 : 1409 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1409 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1410 : 1410 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1410 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 224 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1411 : 1411 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1411 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1412 : 1412 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1412 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1413 : 1413 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1413 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 173 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1414 : 1414 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1414 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 209 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1415 : 1415 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1415 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1416 : 1416 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1416 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 38 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1417 : 1417 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1417 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1418 : 1418 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1418 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1419 : 1419 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1419 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1420 : 1420 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1420 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1421 : 1421 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1421 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1422 : 1422 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1422 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1423 : 1423 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1423 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1424 : 1424 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1424 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 129 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk56 : ∀ i ∈ List.range' 1400 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1400 ∨ i = 1401 ∨ i = 1402 ∨ i = 1403 ∨ i = 1404 ∨ i = 1405 ∨ i = 1406 ∨ i = 1407 ∨ i = 1408 ∨ i = 1409 ∨ i = 1410 ∨ i = 1411 ∨ i = 1412 ∨ i = 1413 ∨ i = 1414 ∨ i = 1415 ∨ i = 1416 ∨ i = 1417 ∨ i = 1418 ∨ i = 1419 ∨ i = 1420 ∨ i = 1421 ∨ i = 1422 ∨ i = 1423 ∨ i = 1424 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1400, cov13_1401, cov13_1402, cov13_1403, cov13_1404, cov13_1405, cov13_1406, cov13_1407, cov13_1408, cov13_1409, cov13_1410, cov13_1411, cov13_1412, cov13_1413, cov13_1414, cov13_1415, cov13_1416, cov13_1417, cov13_1418, cov13_1419, cov13_1420, cov13_1421, cov13_1422, cov13_1423, cov13_1424]

end SymPlGH.Paper.Census
