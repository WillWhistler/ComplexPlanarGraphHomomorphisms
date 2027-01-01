module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1575 : 1575 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1575 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1576 : 1576 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1576 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1577 : 1577 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1577 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1578 : 1578 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1578 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1579 : 1579 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1579 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1580 : 1580 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1580 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 206 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1581 : 1581 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1581 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1582 : 1582 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1582 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1583 : 1583 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1583 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1584 : 1584 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1584 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 54 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1585 : 1585 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1585 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1586 : 1586 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1586 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1587 : 1587 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1587 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1588 : 1588 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1588 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1589 : 1589 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1589 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 217 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1590 : 1590 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1590 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1591 : 1591 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1591 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1592 : 1592 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1592 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_70.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub70 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1593 : 1593 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1593 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1594 : 1594 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1594 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1595 : 1595 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1595 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1596 : 1596 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1596 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1597 : 1597 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1597 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1598 : 1598 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1598 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1599 : 1599 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1599 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk63 : ∀ i ∈ List.range' 1575 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1575 ∨ i = 1576 ∨ i = 1577 ∨ i = 1578 ∨ i = 1579 ∨ i = 1580 ∨ i = 1581 ∨ i = 1582 ∨ i = 1583 ∨ i = 1584 ∨ i = 1585 ∨ i = 1586 ∨ i = 1587 ∨ i = 1588 ∨ i = 1589 ∨ i = 1590 ∨ i = 1591 ∨ i = 1592 ∨ i = 1593 ∨ i = 1594 ∨ i = 1595 ∨ i = 1596 ∨ i = 1597 ∨ i = 1598 ∨ i = 1599 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1575, cov13_1576, cov13_1577, cov13_1578, cov13_1579, cov13_1580, cov13_1581, cov13_1582, cov13_1583, cov13_1584, cov13_1585, cov13_1586, cov13_1587, cov13_1588, cov13_1589, cov13_1590, cov13_1591, cov13_1592, cov13_1593, cov13_1594, cov13_1595, cov13_1596, cov13_1597, cov13_1598, cov13_1599]

end SymPlGH.Paper.Census
