module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1650 : 1650 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1650 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1651 : 1651 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1651 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 135 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1652 : 1652 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1652 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1653 : 1653 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1653 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1654 : 1654 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1654 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 100 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1655 : 1655 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1655 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1656 : 1656 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1656 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1657 : 1657 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1657 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 85 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1658 : 1658 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1658 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1659 : 1659 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1659 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1660 : 1660 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1660 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1661 : 1661 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1661 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 21 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1662 : 1662 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1662 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1663 : 1663 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1663 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1664 : 1664 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1664 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1665 : 1665 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1665 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 183 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1666 : 1666 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1666 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1667 : 1667 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1667 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 179 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1668 : 1668 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1668 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1669 : 1669 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1669 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1670 : 1670 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1670 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1671 : 1671 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1671 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1672 : 1672 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1672 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1673 : 1673 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1673 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1674 : 1674 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1674 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk66 : ∀ i ∈ List.range' 1650 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1650 ∨ i = 1651 ∨ i = 1652 ∨ i = 1653 ∨ i = 1654 ∨ i = 1655 ∨ i = 1656 ∨ i = 1657 ∨ i = 1658 ∨ i = 1659 ∨ i = 1660 ∨ i = 1661 ∨ i = 1662 ∨ i = 1663 ∨ i = 1664 ∨ i = 1665 ∨ i = 1666 ∨ i = 1667 ∨ i = 1668 ∨ i = 1669 ∨ i = 1670 ∨ i = 1671 ∨ i = 1672 ∨ i = 1673 ∨ i = 1674 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1650, cov13_1651, cov13_1652, cov13_1653, cov13_1654, cov13_1655, cov13_1656, cov13_1657, cov13_1658, cov13_1659, cov13_1660, cov13_1661, cov13_1662, cov13_1663, cov13_1664, cov13_1665, cov13_1666, cov13_1667, cov13_1668, cov13_1669, cov13_1670, cov13_1671, cov13_1672, cov13_1673, cov13_1674]

end SymPlGH.Paper.Census
