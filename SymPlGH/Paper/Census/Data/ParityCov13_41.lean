module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_1025 : 1025 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1025 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1026 : 1026 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1026 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1027 : 1027 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1027 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1028 : 1028 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1028 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 139 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1029 : 1029 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1029 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1030 : 1030 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1030 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1031 : 1031 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1031 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1032 : 1032 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1032 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 60 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1033 : 1033 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1033 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1034 : 1034 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1034 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 154 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1035 : 1035 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1035 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1036 : 1036 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1036 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_51.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub51 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1037 : 1037 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1037 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 215 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1038 : 1038 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1038 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1039 : 1039 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1039 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1040 : 1040 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1040 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1041 : 1041 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1041 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 171 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1042 : 1042 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1042 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1043 : 1043 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1043 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1044 : 1044 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1044 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_1045 : 1045 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1045 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 249 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1046 : 1046 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1046 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1047 : 1047 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1047 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1048 : 1048 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1048 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_1049 : 1049 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 1049 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk41 : ∀ i ∈ List.range' 1025 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 1025 ∨ i = 1026 ∨ i = 1027 ∨ i = 1028 ∨ i = 1029 ∨ i = 1030 ∨ i = 1031 ∨ i = 1032 ∨ i = 1033 ∨ i = 1034 ∨ i = 1035 ∨ i = 1036 ∨ i = 1037 ∨ i = 1038 ∨ i = 1039 ∨ i = 1040 ∨ i = 1041 ∨ i = 1042 ∨ i = 1043 ∨ i = 1044 ∨ i = 1045 ∨ i = 1046 ∨ i = 1047 ∨ i = 1048 ∨ i = 1049 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_1025, cov13_1026, cov13_1027, cov13_1028, cov13_1029, cov13_1030, cov13_1031, cov13_1032, cov13_1033, cov13_1034, cov13_1035, cov13_1036, cov13_1037, cov13_1038, cov13_1039, cov13_1040, cov13_1041, cov13_1042, cov13_1043, cov13_1044, cov13_1045, cov13_1046, cov13_1047, cov13_1048, cov13_1049]

end SymPlGH.Paper.Census
