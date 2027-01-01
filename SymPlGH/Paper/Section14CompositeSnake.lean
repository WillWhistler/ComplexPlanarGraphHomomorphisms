module

public import SymPlGH.Paper.Section14CompositeBeta

/-!
# The snake of a string (Section 14.10, Lemma 14.43)

The cup of a string `Y` beside `Y`, followed by `Y` beside the pairing of `Y`, is the identity of `Y` on the indices of
its strings (`snake_eqOn`); the discs of the trees and of the forms bend wires of the colour and strings of nodes with it.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {d : ℕ → ℕ}

/-- **The snake**: the cup of `Y` beside `Y`, then `Y` beside the pairing of `Y`, is the identity of `Y`. -/
theorem snake_eqOn (Y : Word) :
    NVal.EqOn d (NVal.comp d (NVal.tensor (NVal.cupOf Y) (NVal.idOn Y)) (NVal.tensor (NVal.idOn Y) (NVal.capOf Y)))
      (NVal.idOn Y) := by
  have hY : (WordNode.dualWord Y).length = Y.length := length_dualWord Y
  refine ⟨by simp [NVal.comp, NVal.tensor, NVal.cupOf, NVal.idOn], by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf], fun o i ho hi => ?_⟩
  change Valid d (Y ++ []) o at ho
  change Valid d ([] ++ Y) i at hi
  simp only [List.append_nil, List.nil_append] at ho hi
  have lo := valid_length ho
  have li := valid_length hi
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.cupOf, NVal.idOn, NVal.capOf])]
  show sumOver d ((Y ++ WordNode.dualWord Y) ++ Y) _ = _
  rw [sumOver_app, sumOver_app]
  have step : ∀ a, Valid d Y a → ∀ b, Valid d (WordNode.dualWord Y) b → ∀ c, Valid d Y c →
      (NVal.tensor (NVal.idOn Y) (NVal.capOf Y)).f o (a ++ b ++ c) *
        (NVal.tensor (NVal.cupOf Y) (NVal.idOn Y)).f (a ++ b ++ c) i =
      (if o = a then 1 else 0) * ((if c = b.reverse then 1 else 0) * (if b = a.reverse then 1 else 0) *
        (if c = i then 1 else 0)) := by
    intro a ha b hb c hc
    have la := valid_length ha
    have lb := valid_length hb
    have lc := valid_length hc
    rw [hY] at lb
    simp only [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, List.length_append, List.length_nil]
    have e1 : List.take Y.length (a ++ b ++ c) = a := by rw [List.append_assoc]; exact List.take_left' la
    have e2 : List.drop Y.length (a ++ b ++ c) = b ++ c := by rw [List.append_assoc]; exact List.drop_left' la
    have e3 : List.take (Y.length + (WordNode.dualWord Y).length) (a ++ b ++ c) = a ++ b := by
      exact List.take_left' (by simp [la, lb, hY])
    have e4 : List.drop (Y.length + (WordNode.dualWord Y).length) (a ++ b ++ c) = c := by
      exact List.drop_left' (by simp [la, lb, hY])
    rw [e1, e2, e3, e4, List.take_left' (l₁ := a) la, List.drop_left' (l₁ := a) la,
      List.take_left' (l₁ := b) (by rw [lb]), List.drop_left' (l₁ := b) (by rw [lb]),
      List.take_of_length_le (le_of_eq lo), List.drop_of_length_le (le_of_eq lo)]
    simp only [List.take_zero, List.drop_zero, true_and]
    by_cases h1 : o = a <;> by_cases h2 : c = b.reverse <;> by_cases h3 : b = a.reverse <;> by_cases h4 : c = i <;>
      simp [h1, h2, h3, h4]
  refine (sumOver_congr d Y fun a ha => sumOver_congr d _ fun b hb => sumOver_congr d Y fun c hc =>
    step a ha b hb c hc).trans ?_
  simp only [sumOver_mul_left]
  rw [sumOver_delta_l d Y o ho]
  have vr : Valid d (WordNode.dualWord Y) o.reverse := valid_dualWord_reverse ho
  have e5 : ∀ b, (sumOver d Y fun c => (if c = b.reverse then (1 : ℂ) else 0) * (if b = o.reverse then 1 else 0) *
      (if c = i then 1 else 0)) = (if o.reverse = b then 1 else 0) * (if b.reverse = i then 1 else 0) := by
    intro b
    by_cases hb : b = o.reverse
    · subst hb
      simp only [if_true, mul_one, List.reverse_reverse]
      rw [show (fun c => (if c = o then (1 : ℂ) else 0) * (if c = i then 1 else 0)) =
        fun c => (if c = i then 1 else 0) * (if c = o then 1 else 0) from funext fun c => mul_comm _ _]
      rw [sumOver_delta_r d Y o ho]
      simp
    · have hb' : ¬ o.reverse = b := fun h => hb h.symm
      simp [hb, hb', sumOver_zero_v]
  simp only [e5]
  rw [sumOver_delta_l d _ o.reverse vr]
  simp [NVal.idOn]

end SymPlGH.Paper.Section14Composite
