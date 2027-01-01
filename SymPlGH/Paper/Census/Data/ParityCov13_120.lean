module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3000 : 3000 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3000 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3001 : 3001 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3001 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_66.getD 144 ⟨0, .loop 0, 0, []⟩, steps13_sub66 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3002 : 3002 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3002 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_31.getD 166 ⟨0, .loop 0, 0, []⟩, steps13_sub31 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3003 : 3003 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3003 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_37.getD 188 ⟨0, .loop 0, 0, []⟩, steps13_sub37 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3004 : 3004 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3004 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3005 : 3005 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3005 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 109 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3006 : 3006 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3006 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3007 : 3007 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3007 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_52.getD 30 ⟨0, .loop 0, 0, []⟩, steps13_sub52 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3008 : 3008 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3008 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 211 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3009 : 3009 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3009 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 151 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3010 : 3010 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3010 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_5.getD 207 ⟨0, .loop 0, 0, []⟩, steps13_sub5 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3011 : 3011 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3011 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3012 : 3012 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3012 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3013 : 3013 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3013 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 191 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3014 : 3014 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3014 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 202 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3015 : 3015 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3015 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_4.getD 24 ⟨0, .loop 0, 0, []⟩, steps13_sub4 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3016 : 3016 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3016 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3017 : 3017 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3017 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3018 : 3018 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3018 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_56.getD 73 ⟨0, .loop 0, 0, []⟩, steps13_sub56 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3019 : 3019 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3019 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3020 : 3020 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3020 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 25 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3021 : 3021 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3021 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3022 : 3022 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3022 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_67.getD 235 ⟨0, .loop 0, 0, []⟩, steps13_sub67 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3023 : 3023 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3023 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 193 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3024 : 3024 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3024 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 17 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk120 : ∀ i ∈ List.range' 3000 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3000 ∨ i = 3001 ∨ i = 3002 ∨ i = 3003 ∨ i = 3004 ∨ i = 3005 ∨ i = 3006 ∨ i = 3007 ∨ i = 3008 ∨ i = 3009 ∨ i = 3010 ∨ i = 3011 ∨ i = 3012 ∨ i = 3013 ∨ i = 3014 ∨ i = 3015 ∨ i = 3016 ∨ i = 3017 ∨ i = 3018 ∨ i = 3019 ∨ i = 3020 ∨ i = 3021 ∨ i = 3022 ∨ i = 3023 ∨ i = 3024 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3000, cov13_3001, cov13_3002, cov13_3003, cov13_3004, cov13_3005, cov13_3006, cov13_3007, cov13_3008, cov13_3009, cov13_3010, cov13_3011, cov13_3012, cov13_3013, cov13_3014, cov13_3015, cov13_3016, cov13_3017, cov13_3018, cov13_3019, cov13_3020, cov13_3021, cov13_3022, cov13_3023, cov13_3024]

end SymPlGH.Paper.Census
