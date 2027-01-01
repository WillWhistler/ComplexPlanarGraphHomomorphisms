module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3125 : 3125 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3125 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_25.getD 238 ⟨0, .loop 0, 0, []⟩, steps13_sub25 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3126 : 3126 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3126 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_3.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub3 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3127 : 3127 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3127 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_44.getD 239 ⟨0, .loop 0, 0, []⟩, steps13_sub44 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3128 : 3128 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3128 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3129 : 3129 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3129 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_16.getD 87 ⟨0, .loop 0, 0, []⟩, steps13_sub16 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3130 : 3130 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3130 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_8.getD 115 ⟨0, .loop 0, 0, []⟩, steps13_sub8 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3131 : 3131 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3131 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_40.getD 246 ⟨0, .loop 0, 0, []⟩, steps13_sub40 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3132 : 3132 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3132 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 203 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3133 : 3133 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3133 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_11.getD 219 ⟨0, .loop 0, 0, []⟩, steps13_sub11 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3134 : 3134 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3134 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_7.getD 49 ⟨0, .loop 0, 0, []⟩, steps13_sub7 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3135 : 3135 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3135 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_34.getD 108 ⟨0, .loop 0, 0, []⟩, steps13_sub34 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3136 : 3136 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3136 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_59.getD 165 ⟨0, .loop 0, 0, []⟩, steps13_sub59 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3137 : 3137 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3137 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_35.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub35 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3138 : 3138 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3138 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3139 : 3139 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3139 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_22.getD 152 ⟨0, .loop 0, 0, []⟩, steps13_sub22 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3140 : 3140 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3140 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_12.getD 161 ⟨0, .loop 0, 0, []⟩, steps13_sub12 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3141 : 3141 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3141 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3142 : 3142 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3142 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3143 : 3143 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3143 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3144 : 3144 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3144 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 22 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3145 : 3145 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3145 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_13.getD 97 ⟨0, .loop 0, 0, []⟩, steps13_sub13 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3146 : 3146 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3146 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 93 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3147 : 3147 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3147 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_18.getD 124 ⟨0, .loop 0, 0, []⟩, steps13_sub18 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3148 : 3148 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3148 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3149 : 3149 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3149 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_39.getD 102 ⟨0, .loop 0, 0, []⟩, steps13_sub39 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk125 : ∀ i ∈ List.range' 3125 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3125 ∨ i = 3126 ∨ i = 3127 ∨ i = 3128 ∨ i = 3129 ∨ i = 3130 ∨ i = 3131 ∨ i = 3132 ∨ i = 3133 ∨ i = 3134 ∨ i = 3135 ∨ i = 3136 ∨ i = 3137 ∨ i = 3138 ∨ i = 3139 ∨ i = 3140 ∨ i = 3141 ∨ i = 3142 ∨ i = 3143 ∨ i = 3144 ∨ i = 3145 ∨ i = 3146 ∨ i = 3147 ∨ i = 3148 ∨ i = 3149 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3125, cov13_3126, cov13_3127, cov13_3128, cov13_3129, cov13_3130, cov13_3131, cov13_3132, cov13_3133, cov13_3134, cov13_3135, cov13_3136, cov13_3137, cov13_3138, cov13_3139, cov13_3140, cov13_3141, cov13_3142, cov13_3143, cov13_3144, cov13_3145, cov13_3146, cov13_3147, cov13_3148, cov13_3149]

end SymPlGH.Paper.Census
