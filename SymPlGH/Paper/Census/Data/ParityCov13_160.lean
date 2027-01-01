module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4000 : 4000 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4000 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4001 : 4001 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4001 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 42 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4002 : 4002 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4002 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 25 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4003 : 4003 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4003 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 197 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4004 : 4004 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4004 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4005 : 4005 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4005 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 178 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4006 : 4006 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4006 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 172 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4007 : 4007 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4007 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 66 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4008 : 4008 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4008 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 27 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4009 : 4009 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4009 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 244 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4010 : 4010 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4010 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4011 : 4011 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4011 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_20.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub20 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4012 : 4012 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4012 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 61 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4013 : 4013 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4013 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4014 : 4014 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4014 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4015 : 4015 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4015 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 196 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4016 : 4016 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4016 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_65.getD 240 ⟨0, .loop 0, 0, []⟩, steps13_sub65 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4017 : 4017 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4017 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 160 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4018 : 4018 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4018 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 204 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4019 : 4019 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4019 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_54.getD 137 ⟨0, .loop 0, 0, []⟩, steps13_sub54 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4020 : 4020 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4020 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4021 : 4021 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4021 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4022 : 4022 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4022 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4023 : 4023 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4023 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_6.getD 229 ⟨0, .loop 0, 0, []⟩, steps13_sub6 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4024 : 4024 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4024 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 243 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk160 : ∀ i ∈ List.range' 4000 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4000 ∨ i = 4001 ∨ i = 4002 ∨ i = 4003 ∨ i = 4004 ∨ i = 4005 ∨ i = 4006 ∨ i = 4007 ∨ i = 4008 ∨ i = 4009 ∨ i = 4010 ∨ i = 4011 ∨ i = 4012 ∨ i = 4013 ∨ i = 4014 ∨ i = 4015 ∨ i = 4016 ∨ i = 4017 ∨ i = 4018 ∨ i = 4019 ∨ i = 4020 ∨ i = 4021 ∨ i = 4022 ∨ i = 4023 ∨ i = 4024 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4000, cov13_4001, cov13_4002, cov13_4003, cov13_4004, cov13_4005, cov13_4006, cov13_4007, cov13_4008, cov13_4009, cov13_4010, cov13_4011, cov13_4012, cov13_4013, cov13_4014, cov13_4015, cov13_4016, cov13_4017, cov13_4018, cov13_4019, cov13_4020, cov13_4021, cov13_4022, cov13_4023, cov13_4024]

end SymPlGH.Paper.Census
