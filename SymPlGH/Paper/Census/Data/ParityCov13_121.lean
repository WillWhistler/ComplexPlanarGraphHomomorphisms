module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3025 : 3025 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3025 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_60.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub60 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3026 : 3026 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3026 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 227 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3027 : 3027 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3027 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 125 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3028 : 3028 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3028 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 7 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3029 : 3029 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3029 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_21.getD 217 ⟨0, .loop 0, 0, []⟩, steps13_sub21 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3030 : 3030 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3030 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_64.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub64 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3031 : 3031 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3031 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3032 : 3032 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3032 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3033 : 3033 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3033 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3034 : 3034 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3034 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 158 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3035 : 3035 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3035 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3036 : 3036 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3036 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 78 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3037 : 3037 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3037 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 155 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3038 : 3038 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3038 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 162 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3039 : 3039 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3039 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_14.getD 113 ⟨0, .loop 0, 0, []⟩, steps13_sub14 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3040 : 3040 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3040 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 247 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3041 : 3041 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3041 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3042 : 3042 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3042 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_1.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub1 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3043 : 3043 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3043 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 136 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3044 : 3044 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3044 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3045 : 3045 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3045 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_28.getD 59 ⟨0, .loop 0, 0, []⟩, steps13_sub28 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3046 : 3046 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3046 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3047 : 3047 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3047 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_15.getD 148 ⟨0, .loop 0, 0, []⟩, steps13_sub15 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3048 : 3048 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3048 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_41.getD 33 ⟨0, .loop 0, 0, []⟩, steps13_sub41 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3049 : 3049 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3049 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 130 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk121 : ∀ i ∈ List.range' 3025 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3025 ∨ i = 3026 ∨ i = 3027 ∨ i = 3028 ∨ i = 3029 ∨ i = 3030 ∨ i = 3031 ∨ i = 3032 ∨ i = 3033 ∨ i = 3034 ∨ i = 3035 ∨ i = 3036 ∨ i = 3037 ∨ i = 3038 ∨ i = 3039 ∨ i = 3040 ∨ i = 3041 ∨ i = 3042 ∨ i = 3043 ∨ i = 3044 ∨ i = 3045 ∨ i = 3046 ∨ i = 3047 ∨ i = 3048 ∨ i = 3049 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3025, cov13_3026, cov13_3027, cov13_3028, cov13_3029, cov13_3030, cov13_3031, cov13_3032, cov13_3033, cov13_3034, cov13_3035, cov13_3036, cov13_3037, cov13_3038, cov13_3039, cov13_3040, cov13_3041, cov13_3042, cov13_3043, cov13_3044, cov13_3045, cov13_3046, cov13_3047, cov13_3048, cov13_3049]

end SymPlGH.Paper.Census
