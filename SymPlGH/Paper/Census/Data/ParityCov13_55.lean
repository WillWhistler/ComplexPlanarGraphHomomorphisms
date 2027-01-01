module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1375 : 1375 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1375 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1376 : 1376 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1376 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1377 : 1377 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1377 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1378 : 1378 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1378 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1379 : 1379 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1379 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1380 : 1380 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1380 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1381 : 1381 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1381 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1382 : 1382 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1382 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 32 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1383 : 1383 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1383 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1384 : 1384 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1384 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_45.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub45 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1385 : 1385 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1385 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1386 : 1386 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1386 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1387 : 1387 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1387 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1388 : 1388 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1388 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1389 : 1389 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1389 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1390 : 1390 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1390 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1391 : 1391 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1391 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1392 : 1392 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1392 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1393 : 1393 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1393 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1394 : 1394 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1394 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1395 : 1395 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1395 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1396 : 1396 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1396 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1397 : 1397 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1397 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1398 : 1398 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1398 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 48 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1399 : 1399 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1399 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk55 : ∀ i ∈ List.range' 1375 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1375 ∨ i = 1376 ∨ i = 1377 ∨ i = 1378 ∨ i = 1379 ∨ i = 1380 ∨ i = 1381 ∨ i = 1382 ∨ i = 1383 ∨ i = 1384 ∨ i = 1385 ∨ i = 1386 ∨ i = 1387 ∨ i = 1388 ∨ i = 1389 ∨ i = 1390 ∨ i = 1391 ∨ i = 1392 ∨ i = 1393 ∨ i = 1394 ∨ i = 1395 ∨ i = 1396 ∨ i = 1397 ∨ i = 1398 ∨ i = 1399 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1375, cov13_1376, cov13_1377, cov13_1378, cov13_1379, cov13_1380, cov13_1381, cov13_1382, cov13_1383, cov13_1384, cov13_1385, cov13_1386, cov13_1387, cov13_1388, cov13_1389, cov13_1390, cov13_1391, cov13_1392, cov13_1393, cov13_1394, cov13_1395, cov13_1396, cov13_1397, cov13_1398, cov13_1399]

end SymPlGH.Paper.Census
