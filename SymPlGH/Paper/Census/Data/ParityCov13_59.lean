module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1475 : 1475 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1475 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1476 : 1476 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1476 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1477 : 1477 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1477 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1478 : 1478 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1478 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1479 : 1479 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1479 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 119 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1480 : 1480 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1480 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 126 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1481 : 1481 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1481 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1482 : 1482 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1482 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_24.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub24 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1483 : 1483 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1483 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1484 : 1484 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1484 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1485 : 1485 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1485 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1486 : 1486 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1486 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1487 : 1487 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1487 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1488 : 1488 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1488 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 95 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1489 : 1489 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1489 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1490 : 1490 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1490 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 175 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1491 : 1491 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1491 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_69.getD 39 ⟨0, .loop 0, 0, []⟩, steps13_sub69 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1492 : 1492 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1492 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 236 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1493 : 1493 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1493 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1494 : 1494 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1494 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1495 : 1495 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1495 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1496 : 1496 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1496 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1497 : 1497 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1497 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1498 : 1498 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1498 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1499 : 1499 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1499 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk59 : ∀ i ∈ List.range' 1475 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1475 ∨ i = 1476 ∨ i = 1477 ∨ i = 1478 ∨ i = 1479 ∨ i = 1480 ∨ i = 1481 ∨ i = 1482 ∨ i = 1483 ∨ i = 1484 ∨ i = 1485 ∨ i = 1486 ∨ i = 1487 ∨ i = 1488 ∨ i = 1489 ∨ i = 1490 ∨ i = 1491 ∨ i = 1492 ∨ i = 1493 ∨ i = 1494 ∨ i = 1495 ∨ i = 1496 ∨ i = 1497 ∨ i = 1498 ∨ i = 1499 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1475, cov13_1476, cov13_1477, cov13_1478, cov13_1479, cov13_1480, cov13_1481, cov13_1482, cov13_1483, cov13_1484, cov13_1485, cov13_1486, cov13_1487, cov13_1488, cov13_1489, cov13_1490, cov13_1491, cov13_1492, cov13_1493, cov13_1494, cov13_1495, cov13_1496, cov13_1497, cov13_1498, cov13_1499]

end SymPlGH.Paper.Census
