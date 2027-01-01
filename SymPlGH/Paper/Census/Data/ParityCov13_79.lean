module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1975 : 1975 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1975 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 12 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1976 : 1976 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1976 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 44 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1977 : 1977 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1977 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 70 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1978 : 1978 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1978 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1979 : 1979 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1979 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 2 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1980 : 1980 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1980 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1981 : 1981 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1981 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1982 : 1982 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1982 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1983 : 1983 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1983 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 112 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1984 : 1984 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1984 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1985 : 1985 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1985 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1986 : 1986 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1986 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 159 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1987 : 1987 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1987 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1988 : 1988 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1988 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1989 : 1989 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1989 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 114 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1990 : 1990 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1990 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1991 : 1991 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1991 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1992 : 1992 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1992 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 4 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1993 : 1993 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1993 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_58.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub58 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1994 : 1994 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1994 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1995 : 1995 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1995 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1996 : 1996 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1996 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1997 : 1997 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1997 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 19 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1998 : 1998 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1998 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 36 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1999 : 1999 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1999 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 178 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk79 : ∀ i ∈ List.range' 1975 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1975 ∨ i = 1976 ∨ i = 1977 ∨ i = 1978 ∨ i = 1979 ∨ i = 1980 ∨ i = 1981 ∨ i = 1982 ∨ i = 1983 ∨ i = 1984 ∨ i = 1985 ∨ i = 1986 ∨ i = 1987 ∨ i = 1988 ∨ i = 1989 ∨ i = 1990 ∨ i = 1991 ∨ i = 1992 ∨ i = 1993 ∨ i = 1994 ∨ i = 1995 ∨ i = 1996 ∨ i = 1997 ∨ i = 1998 ∨ i = 1999 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1975, cov13_1976, cov13_1977, cov13_1978, cov13_1979, cov13_1980, cov13_1981, cov13_1982, cov13_1983, cov13_1984, cov13_1985, cov13_1986, cov13_1987, cov13_1988, cov13_1989, cov13_1990, cov13_1991, cov13_1992, cov13_1993, cov13_1994, cov13_1995, cov13_1996, cov13_1997, cov13_1998, cov13_1999]

end SymPlGH.Paper.Census
