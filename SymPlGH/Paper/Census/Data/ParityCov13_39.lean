module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_975 : 975 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 975 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 146 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_976 : 976 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 976 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 116 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_977 : 977 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 977 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 157 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_978 : 978 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 978 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_979 : 979 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 979 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 13 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_980 : 980 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 980 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_981 : 981 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 981 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_982 : 982 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 982 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 121 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_983 : 983 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 983 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 117 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_984 : 984 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 984 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 57 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_985 : 985 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 985 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_986 : 986 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 986 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_987 : 987 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 987 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 194 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_988 : 988 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 988 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_989 : 989 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 989 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_990 : 990 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 990 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_991 : 991 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 991 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 168 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_992 : 992 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 992 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 187 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_993 : 993 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 993 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 241 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_994 : 994 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 994 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_995 : 995 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 995 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_996 : 996 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 996 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_997 : 997 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 997 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_998 : 998 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 998 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_999 : 999 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 999 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk39 : ∀ i ∈ List.range' 975 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 975 ∨ i = 976 ∨ i = 977 ∨ i = 978 ∨ i = 979 ∨ i = 980 ∨ i = 981 ∨ i = 982 ∨ i = 983 ∨ i = 984 ∨ i = 985 ∨ i = 986 ∨ i = 987 ∨ i = 988 ∨ i = 989 ∨ i = 990 ∨ i = 991 ∨ i = 992 ∨ i = 993 ∨ i = 994 ∨ i = 995 ∨ i = 996 ∨ i = 997 ∨ i = 998 ∨ i = 999 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_975, cov13_976, cov13_977, cov13_978, cov13_979, cov13_980, cov13_981, cov13_982, cov13_983, cov13_984, cov13_985, cov13_986, cov13_987, cov13_988, cov13_989, cov13_990, cov13_991, cov13_992, cov13_993, cov13_994, cov13_995, cov13_996, cov13_997, cov13_998, cov13_999]

end SymPlGH.Paper.Census
