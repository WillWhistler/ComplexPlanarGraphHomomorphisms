module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1500 : 1500 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1500 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1501 : 1501 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1501 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1502 : 1502 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1502 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1503 : 1503 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1503 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 43 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1504 : 1504 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1504 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1505 : 1505 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1505 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1506 : 1506 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1506 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 111 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1507 : 1507 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1507 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1508 : 1508 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1508 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1509 : 1509 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1509 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 205 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1510 : 1510 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1510 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1511 : 1511 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1511 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1512 : 1512 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1512 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1513 : 1513 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1513 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1514 : 1514 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1514 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 94 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1515 : 1515 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1515 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1516 : 1516 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1516 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1517 : 1517 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1517 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1518 : 1518 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1518 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1519 : 1519 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1519 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 32 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1520 : 1520 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1520 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 142 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1521 : 1521 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1521 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1522 : 1522 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1522 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 69 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1523 : 1523 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1523 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1524 : 1524 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1524 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 131 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk60 : ∀ i ∈ List.range' 1500 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1500 ∨ i = 1501 ∨ i = 1502 ∨ i = 1503 ∨ i = 1504 ∨ i = 1505 ∨ i = 1506 ∨ i = 1507 ∨ i = 1508 ∨ i = 1509 ∨ i = 1510 ∨ i = 1511 ∨ i = 1512 ∨ i = 1513 ∨ i = 1514 ∨ i = 1515 ∨ i = 1516 ∨ i = 1517 ∨ i = 1518 ∨ i = 1519 ∨ i = 1520 ∨ i = 1521 ∨ i = 1522 ∨ i = 1523 ∨ i = 1524 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1500, cov13_1501, cov13_1502, cov13_1503, cov13_1504, cov13_1505, cov13_1506, cov13_1507, cov13_1508, cov13_1509, cov13_1510, cov13_1511, cov13_1512, cov13_1513, cov13_1514, cov13_1515, cov13_1516, cov13_1517, cov13_1518, cov13_1519, cov13_1520, cov13_1521, cov13_1522, cov13_1523, cov13_1524]

end SymPlGH.Paper.Census
