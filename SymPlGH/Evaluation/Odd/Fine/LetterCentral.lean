module

public import SymPlGH.Evaluation.Odd.Fine.OpenedLetter

/-!
# A passing element acts equally on both sides of the opened letter (Lemma 15.17)

Lemma 15.17 (`z^L_l` commutes with `N`, and `z_c` is central in `𝒜`).
If the right action of an element `T` of the reference on the opening of the carrier is its left
action (`PassesCarrier m η D.c T`), then on the letter over the corner the left and right actions
of the corner element `Vᴴ T V` agree (`OpenedLetterData.left_eq_right_of_passes`): in the image
category the position commutes with the letter (`BimImage.imUnitCommutes_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedLetterData

variable (D : OpenedLetterData laws std hV hp)

/-- **A passing element acts equally on both sides of the opened letter.** -/
theorem left_eq_right_of_passes (T : regularAlg m laws)
    (pass : PassesCarrier m η D.c (T : Matrix X X ℂ)) :
    D.letter.bim.left (⟨cornerHom hV T, T, rfl⟩ : cornerAlg hV) =
      D.letter.bim.right (op (⟨cornerHom hV T, T, rfl⟩ : cornerAlg hV)) := by
  change (Supported.recast D.supported).left _ = (Supported.recast D.supported).right _
  rw [Supported.cornerLeft_mk, Supported.cornerRight_mk]
  change (Vᴴ * (T : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ) =
    (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m η D.c (T : Matrix X X ℂ) *
      (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ))
  unfold PassesCarrier at pass
  rw [pass, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

end OpenedLetterData

end SymPlGH.Evaluation.Odd.Fine
