module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1700 : 1700 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1700 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1701 : 1701 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1701 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 32 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1702 : 1702 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1702 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1703 : 1703 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1703 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1704 : 1704 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1704 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1705 : 1705 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1705 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 83 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1706 : 1706 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1706 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1707 : 1707 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1707 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 103 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1708 : 1708 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1708 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1709 : 1709 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1709 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_0.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub0 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1710 : 1710 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1710 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1711 : 1711 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1711 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1712 : 1712 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1712 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 230 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1713 : 1713 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1713 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1714 : 1714 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1714 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1715 : 1715 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1715 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 9 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1716 : 1716 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1716 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1717 : 1717 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1717 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1718 : 1718 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1718 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 195 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1719 : 1719 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1719 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1720 : 1720 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1720 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1721 : 1721 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1721 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1722 : 1722 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1722 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1723 : 1723 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1723 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 52 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1724 : 1724 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1724 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk68 : ∀ i ∈ List.range' 1700 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1700 ∨ i = 1701 ∨ i = 1702 ∨ i = 1703 ∨ i = 1704 ∨ i = 1705 ∨ i = 1706 ∨ i = 1707 ∨ i = 1708 ∨ i = 1709 ∨ i = 1710 ∨ i = 1711 ∨ i = 1712 ∨ i = 1713 ∨ i = 1714 ∨ i = 1715 ∨ i = 1716 ∨ i = 1717 ∨ i = 1718 ∨ i = 1719 ∨ i = 1720 ∨ i = 1721 ∨ i = 1722 ∨ i = 1723 ∨ i = 1724 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1700, cov13_1701, cov13_1702, cov13_1703, cov13_1704, cov13_1705, cov13_1706, cov13_1707, cov13_1708, cov13_1709, cov13_1710, cov13_1711, cov13_1712, cov13_1713, cov13_1714, cov13_1715, cov13_1716, cov13_1717, cov13_1718, cov13_1719, cov13_1720, cov13_1721, cov13_1722, cov13_1723, cov13_1724]

end SymPlGH.Paper.Census
