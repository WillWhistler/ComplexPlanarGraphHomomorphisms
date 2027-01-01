module

public import SymPlGH.Paper.Census.Data.StepsSub13
public import SymPlGH.Paper.Census.Data.Parity13
public import SymPlGH.Paper.Census.Data.ViaDefs
public import SymPlGH.Paper.Census.AssemblyCore
import all Mathlib.Data.List.Sort

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.Census.GraphCode

theorem cov13_3175 : 3175 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3175 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 86 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3176 : 3176 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3176 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_27.getD 169 ⟨0, .loop 0, 0, []⟩, steps13_sub27 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3177 : 3177 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3177 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_33.getD 199 ⟨0, .loop 0, 0, []⟩, steps13_sub33 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3178 : 3178 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3178 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_32.getD 182 ⟨0, .loop 0, 0, []⟩, steps13_sub32 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3179 : 3179 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3179 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 167 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3180 : 3180 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3180 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3181 : 3181 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3181 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_30.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub30 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3182 : 3182 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3182 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_49.getD 8 ⟨0, .loop 0, 0, []⟩, steps13_sub49 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3183 : 3183 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3183 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3184 : 3184 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3184 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3185 : 3185 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3185 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_29.getD 75 ⟨0, .loop 0, 0, []⟩, steps13_sub29 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3186 : 3186 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3186 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_46.getD 212 ⟨0, .loop 0, 0, []⟩, steps13_sub46 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3187 : 3187 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3187 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_57.getD 10 ⟨0, .loop 0, 0, []⟩, steps13_sub57 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3188 : 3188 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3188 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_36.getD 163 ⟨0, .loop 0, 0, []⟩, steps13_sub36 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3189 : 3189 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3189 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3190 : 3190 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3190 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3191 : 3191 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3191 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_42.getD 50 ⟨0, .loop 0, 0, []⟩, steps13_sub42 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3192 : 3192 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3192 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3193 : 3193 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3193 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3194 : 3194 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3194 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3195 : 3195 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3195 ∧ isLoopOrPendant c.op = true := Or.inl (by decide +kernel)

theorem cov13_3196 : 3196 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3196 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_10.getD 147 ⟨0, .loop 0, 0, []⟩, steps13_sub10 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3197 : 3197 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3197 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_68.getD 98 ⟨0, .loop 0, 0, []⟩, steps13_sub68 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3198 : 3198 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3198 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_38.getD 122 ⟨0, .loop 0, 0, []⟩, steps13_sub38 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_3199 : 3199 ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = 3199 ∧ isLoopOrPendant c.op = true :=
  Or.inr ⟨steps13_53.getD 120 ⟨0, .loop 0, 0, []⟩, steps13_sub53 _ (getD_mem_of_lt _ (by decide +kernel)),
    by decide +kernel, by decide +kernel⟩

theorem cov13_chunk127 : ∀ i ∈ List.range' 3175 25, i ∈ parityIdx13 ∨ ∃ c ∈ steps13, c.dst = i ∧ isLoopOrPendant c.op = true := by
  intro i hi
  rw [List.mem_range'_1] at hi
  rcases (show i = 3175 ∨ i = 3176 ∨ i = 3177 ∨ i = 3178 ∨ i = 3179 ∨ i = 3180 ∨ i = 3181 ∨ i = 3182 ∨ i = 3183 ∨ i = 3184 ∨ i = 3185 ∨ i = 3186 ∨ i = 3187 ∨ i = 3188 ∨ i = 3189 ∨ i = 3190 ∨ i = 3191 ∨ i = 3192 ∨ i = 3193 ∨ i = 3194 ∨ i = 3195 ∨ i = 3196 ∨ i = 3197 ∨ i = 3198 ∨ i = 3199 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [cov13_3175, cov13_3176, cov13_3177, cov13_3178, cov13_3179, cov13_3180, cov13_3181, cov13_3182, cov13_3183, cov13_3184, cov13_3185, cov13_3186, cov13_3187, cov13_3188, cov13_3189, cov13_3190, cov13_3191, cov13_3192, cov13_3193, cov13_3194, cov13_3195, cov13_3196, cov13_3197, cov13_3198, cov13_3199]

end SymPlGH.Paper.Census
