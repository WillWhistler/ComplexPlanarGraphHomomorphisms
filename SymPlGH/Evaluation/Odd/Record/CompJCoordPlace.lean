module

public import SymPlGH.Evaluation.Odd.Record.CompJPairMidPlace
public import SymPlGH.Evaluation.Odd.Codes.CoordMidSlices
public import SymPlGH.Evaluation.Odd.Codes.CoordMidAction

/-!
# The action of a new code on the pair from an action of coordinates is an action by places (Lemma 15.17)

Lemma 15.17 (the product through the passage of the pair), Lemma 15.17 (`J` is
braided-commutative), Lemma 15.17.

On an opening of a new code `J`, an action `A` of the coordinates in the middle of the pair gives passed partitions
`Θ_h` which multiply by the product of `J` (`CodeOpening.pointTheta_mul_of_act`) when `A` carries the product: the
double action of two vectors of `J`, the first passed by `q` through the coordinates that the half-passage of `J`
crosses, is the action of their product; and the half-passage of `J` through the first letter carries `A` through `q`
(the half square). A representation `mA` of the coordinates carried to the product of `J` through `q` gives the product
premise (`CodeOpening.pointTheta_mul_of_coords`). When `q` is the passage through the whole opened word, the product
premise follows from the plain form and the braided commutativity of `J` (`CodeOpening.pointTheta_mul_of_coords_cable`).
With the unit and dagger laws of the `Θ_h` the action is an action by places
(`CodeOpening.pointAction_placeAction_of_act`, `CodeOpening.pointAction_placeAction_of_coords`). No factorization of `A`
into legs is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The passed partitions of an action of coordinates multiply by the product of the code when the action carries
the product** (Lemma 15.17): the double action of two vectors of `J`, the first passed by `q` through the
coordinates that the half-passage of `J` crosses, is the action of their product, and the half-passage of `J` through
the first letter carries `A` through `q` (the half square). -/
theorem CodeOpening.pointTheta_mul_of_act (O : CodeOpening N J X) (j : Fin 2)
    (A : X → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (qJ : Matrix (X × (N.family.code (Sum.inr J)).H) ((N.family.code (Sum.inr J)).H × X) ℂ)
    (hAM : ∀ y₁ y₂, ∑ y, ∑ v, ∑ w, ∑ w₁, (O.emb v y * O.emb w y₂ * qJ (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ w', (∑ g, (N.family.code (Sum.inr J)).m g (y₁, y₂) * O.emb w' g) • A w')
    (hsq : ∀ y h w, (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) y h ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * A w =
      ∑ y₂, ∑ w₁, qJ (w₁, y) (y₂, w) • (A w₁ *
        (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr J)) y₂ h ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))))
    (h h' : (N.family.code (Sum.inr J)).H) :
    O.pointTheta j A h * O.pointTheta j A h' =
      ∑ g, (N.family.code (Sum.inr J)).m g (h, h') • O.pointTheta j A g :=
  coordMidSlice_mul_of_act _ O.emb A qJ _ hAM
    (passageBlock_mul_of_passLaws ((pairFirstCarrier period N.V' N.W' j).laws (Sum.inr J))) hsq h h'

end SymPlGH.Evaluation.Odd.Record
