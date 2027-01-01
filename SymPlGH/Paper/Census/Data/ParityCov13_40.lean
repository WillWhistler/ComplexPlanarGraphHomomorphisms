module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1000 : 1000 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1000 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 228 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1001 : 1001 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1001 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1002 : 1002 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1002 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1003 : 1003 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1003 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 16 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1004 : 1004 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1004 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 218 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1005 : 1005 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1005 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1006 : 1006 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1006 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 123 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1007 : 1007 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1007 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 208 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1008 : 1008 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1008 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 104 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1009 : 1009 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1009 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1010 : 1010 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1010 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1011 : 1011 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1011 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 105 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1012 : 1012 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1012 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1013 : 1013 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1013 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1014 : 1014 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1014 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1015 : 1015 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1015 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 200 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1016 : 1016 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1016 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 140 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1017 : 1017 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1017 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 68 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1018 : 1018 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1018 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1019 : 1019 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1019 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 190 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1020 : 1020 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1020 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1021 : 1021 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1021 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 34 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1022 : 1022 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1022 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 26 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1023 : 1023 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1023 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 149 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1024 : 1024 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1024 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 185 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk40 : ∀ i ∈ List.range' 1000 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1000 ∨ i = 1001 ∨ i = 1002 ∨ i = 1003 ∨ i = 1004 ∨ i = 1005 ∨ i = 1006 ∨ i = 1007 ∨ i = 1008 ∨ i = 1009 ∨ i = 1010 ∨ i = 1011 ∨ i = 1012 ∨ i = 1013 ∨ i = 1014 ∨ i = 1015 ∨ i = 1016 ∨ i = 1017 ∨ i = 1018 ∨ i = 1019 ∨ i = 1020 ∨ i = 1021 ∨ i = 1022 ∨ i = 1023 ∨ i = 1024 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1000, cov13_1001, cov13_1002, cov13_1003, cov13_1004, cov13_1005, cov13_1006, cov13_1007, cov13_1008, cov13_1009, cov13_1010, cov13_1011, cov13_1012, cov13_1013, cov13_1014, cov13_1015, cov13_1016, cov13_1017, cov13_1018, cov13_1019, cov13_1020, cov13_1021, cov13_1022, cov13_1023, cov13_1024]

end SymPlGH.Paper.Census
