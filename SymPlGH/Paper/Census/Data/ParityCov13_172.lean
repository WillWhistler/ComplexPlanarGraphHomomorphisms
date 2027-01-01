module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_4300 : 4300 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4300 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 6 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4301 : 4301 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4301 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_17.getD 132 ⟨0, .loop 0, 0, []⟩, steps13_sub17 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4302 : 4302 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4302 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4303 : 4303 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4303 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4304 : 4304 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4304 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4305 : 4305 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4305 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 89 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4306 : 4306 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4306 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 96 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4307 : 4307 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4307 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4308 : 4308 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4308 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 201 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4309 : 4309 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4309 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 51 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4310 : 4310 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4310 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 174 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4311 : 4311 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4311 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 58 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4312 : 4312 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4312 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4313 : 4313 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4313 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 201 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4314 : 4314 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4314 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4315 : 4315 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4315 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_19.getD 105 ⟨0, .loop 0, 0, []⟩, steps13_sub19 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4316 : 4316 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4316 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 223 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4317 : 4317 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4317 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4318 : 4318 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4318 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_55.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub55 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4319 : 4319 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4319 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 213 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4320 : 4320 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4320 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_9.getD 180 ⟨0, .loop 0, 0, []⟩, steps13_sub9 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4321 : 4321 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4321 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4322 : 4322 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4322 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_47.getD 198 ⟨0, .loop 0, 0, []⟩, steps13_sub47 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_4323 : 4323 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4323 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_4324 : 4324 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 4324 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_chunk172 : ∀ i ∈ List.range' 4300 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 4300 ∨ i = 4301 ∨ i = 4302 ∨ i = 4303 ∨ i = 4304 ∨ i = 4305 ∨ i = 4306 ∨ i = 4307 ∨ i = 4308 ∨ i = 4309 ∨ i = 4310 ∨ i = 4311 ∨ i = 4312 ∨ i = 4313 ∨ i = 4314 ∨ i = 4315 ∨ i = 4316 ∨ i = 4317 ∨ i = 4318 ∨ i = 4319 ∨ i = 4320 ∨ i = 4321 ∨ i = 4322 ∨ i = 4323 ∨ i = 4324 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_4300, cov13_4301, cov13_4302, cov13_4303, cov13_4304, cov13_4305, cov13_4306, cov13_4307, cov13_4308, cov13_4309, cov13_4310, cov13_4311, cov13_4312, cov13_4313, cov13_4314, cov13_4315, cov13_4316, cov13_4317, cov13_4318, cov13_4319, cov13_4320, cov13_4321, cov13_4322, cov13_4323, cov13_4324]

end SymPlGH.Paper.Census
