module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3950 : 3950 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3950 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 201 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3951 : 3951 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3951 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 82 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3952 : 3952 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3952 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_63.getD 128 ⟨0, .loop 0, 0, []⟩, steps13_sub63 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3953 : 3953 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3953 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3954 : 3954 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3954 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 15 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3955 : 3955 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3955 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3956 : 3956 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3956 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 156 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3957 : 3957 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3957 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3958 : 3958 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3958 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 56 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3959 : 3959 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3959 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3960 : 3960 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3960 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_26.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub26 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3961 : 3961 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3961 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3962 : 3962 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3962 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3963 : 3963 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3963 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 141 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3964 : 3964 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3964 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 45 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3965 : 3965 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3965 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3966 : 3966 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3966 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_43.getD 40 ⟨0, .loop 0, 0, []⟩, steps13_sub43 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3967 : 3967 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3967 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 226 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3968 : 3968 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3968 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3969 : 3969 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3969 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_50.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub50 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3970 : 3970 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3970 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 62 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3971 : 3971 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3971 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3972 : 3972 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3972 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 214 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3973 : 3973 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3973 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_48.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub48 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3974 : 3974 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3974 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk158 : ∀ i ∈ List.range' 3950 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3950 ∨ i = 3951 ∨ i = 3952 ∨ i = 3953 ∨ i = 3954 ∨ i = 3955 ∨ i = 3956 ∨ i = 3957 ∨ i = 3958 ∨ i = 3959 ∨ i = 3960 ∨ i = 3961 ∨ i = 3962 ∨ i = 3963 ∨ i = 3964 ∨ i = 3965 ∨ i = 3966 ∨ i = 3967 ∨ i = 3968 ∨ i = 3969 ∨ i = 3970 ∨ i = 3971 ∨ i = 3972 ∨ i = 3973 ∨ i = 3974 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3950, cov13_3951, cov13_3952, cov13_3953, cov13_3954, cov13_3955, cov13_3956, cov13_3957, cov13_3958, cov13_3959, cov13_3960, cov13_3961, cov13_3962, cov13_3963, cov13_3964, cov13_3965, cov13_3966, cov13_3967, cov13_3968, cov13_3969, cov13_3970, cov13_3971, cov13_3972, cov13_3973, cov13_3974]

end SymPlGH.Paper.Census
