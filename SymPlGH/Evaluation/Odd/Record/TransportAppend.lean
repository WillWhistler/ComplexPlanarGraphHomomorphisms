module

public import SymPlGH.Evaluation.Odd.Record.TransportRow

/-!
# The slot transport of a concatenation

Lemmas 13.27, 13.25 and 14.37 (the letter updates of a word). The image under `α_h ⊗ I` of a
relative tensor product of lines of two
words is the relative tensor product of the images (`slot_relTensorP`); each image expands in the lines
of the moved word (`slot_line_expand`), and the product of the two expansions is the expansion in the
products of moved lines, with the contraction of the right index of the first word and the left index
of the second at the common block (`slot_relTensorP_lines`). The moved lines of a concatenation are
the products of the moved lines of the parts (`movedLine_append`). So the slot transport of a word is
computed letter by letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Moving a concatenation of selected words moves each part. -/
theorem SelWord.move_append (h : R.Perms) : ∀ sw sw' : SelWord R,
    SelWord.move h (sw ++ sw') = SelWord.move h sw ++ SelWord.move h sw'
  | [], _ => rfl
  | s :: rest, sw' => by
      change _ :: SelWord.move h (rest ++ sw') = _ :: (SelWord.move h rest ++ SelWord.move h sw')
      rw [SelWord.move_append h rest sw']

/-- Casting an index twice is casting along the composite equality. -/
theorem castIdx_trans {n : ℕ} {dim : Fin n → ℕ} {l l' l'' : List (Fin n)} (e : l = l') (e' : l' = l'')
    (i : WordIdx dim l) : castIdx e' (castIdx e i) = castIdx (e.trans e') i := by
  subst e; subst e'; rfl

namespace WordLines

variable {M : MoritaLines R laws} (W : WordLines M)

/-- Lines read along equalities of letter lists multiply as matrix units. -/
theorem relTensorP_castLines (s₁ s₂ : SelWord R) {u₁ u₂ : List (Fin R.letters)} (e₁ : s₁.letters = u₁)
    (e₂ : s₂.letters = u₂) (b c₁ c₂ : Fin M.blocks) (j : Fin (M.size b)) (k j₂ m : Fin (M.size c₁))
    (k₂ : Fin (M.size c₂)) :
    relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u₁) (W.castLine s₁ e₁ b c₁ j k)
        (W.castLine s₂ e₂ c₁ c₂ j₂ k₂) =
      if k = j₂ then relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u₁)
        (W.castLine s₁ e₁ b c₁ j m) (W.castLine s₂ e₂ c₁ c₂ m k₂) else 0 := by
  subst e₁; subst e₂
  exact W.relTensorP_lines s₁ s₂ b c₁ c₂ j k j₂ m k₂

/-- The relative tensor product of cast lines between mismatched blocks vanishes. -/
theorem relTensorP_castLines_off (s₁ s₂ : SelWord R) {u₁ u₂ : List (Fin R.letters)} (e₁ : s₁.letters = u₁)
    (e₂ : s₂.letters = u₂) (b c₁ : Fin M.blocks) (j : Fin (M.size b)) (k : Fin (M.size c₁))
    (b₂ c₂ : Fin M.blocks) (j₂ : Fin (M.size b₂)) (k₂ : Fin (M.size c₂)) (hb : b₂ ≠ c₁) :
    relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u₁) (W.castLine s₁ e₁ b c₁ j k)
        (W.castLine s₂ e₂ b₂ c₂ j₂ k₂) = 0 := by
  subst e₁; subst e₂
  exact W.relTensorP_lines_off s₁ s₂ b c₁ j k b₂ c₂ j₂ k₂ hb

end WordLines

end SymPlGH.Evaluation.Odd.Record
