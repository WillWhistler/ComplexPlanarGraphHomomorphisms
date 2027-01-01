module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_950 : 950 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 950 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 192 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_951 : 951 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 951 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_952 : 952 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 952 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_23.getD 55 ⟨0, .loop 0, 0, []⟩, steps13_sub23 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_953 : 953 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 953 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 145 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_954 : 954 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 954 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 41 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_955 : 955 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 955 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_956 : 956 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 956 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 90 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_957 : 957 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 957 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 177 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_958 : 958 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 958 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_2.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub2 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_959 : 959 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 959 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_960 : 960 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 960 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_961 : 961 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 961 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_962 : 962 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 962 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_963 : 963 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 963 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_964 : 964 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 964 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 176 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_965 : 965 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 965 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_966 : 966 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 966 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 74 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_967 : 967 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 967 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_968 : 968 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 968 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_969 : 969 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 969 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_970 : 970 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 970 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_971 : 971 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 971 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 232 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_972 : 972 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 972 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 18 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_973 : 973 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 973 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 46 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_974 : 974 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 974 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk38 : ∀ i ∈ List.range' 950 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 950 ∨ i = 951 ∨ i = 952 ∨ i = 953 ∨ i = 954 ∨ i = 955 ∨ i = 956 ∨ i = 957 ∨ i = 958 ∨ i = 959 ∨ i = 960 ∨ i = 961 ∨ i = 962 ∨ i = 963 ∨ i = 964 ∨ i = 965 ∨ i = 966 ∨ i = 967 ∨ i = 968 ∨ i = 969 ∨ i = 970 ∨ i = 971 ∨ i = 972 ∨ i = 973 ∨ i = 974 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_950, cov13_951, cov13_952, cov13_953, cov13_954, cov13_955, cov13_956, cov13_957, cov13_958, cov13_959, cov13_960, cov13_961, cov13_962, cov13_963, cov13_964, cov13_965, cov13_966, cov13_967, cov13_968, cov13_969, cov13_970, cov13_971, cov13_972, cov13_973, cov13_974]

end SymPlGH.Paper.Census
