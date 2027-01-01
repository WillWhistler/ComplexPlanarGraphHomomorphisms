module

public import SymPlGH.Evaluation.Odd.Record.OpeningWords
public import SymPlGH.Evaluation.Odd.Fine.CarrierTensorIso
public import SymPlGH.Evaluation.Odd.Fine.OpenedHom

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opening wire is monoidal

Lemmas 13.19, 15.16 and 15.17 (`F(P) ⊗_K F(Q) ≅ F(P ⊗ Q)`).

The opened carriers at a component map into the opened words of the record by `V ⊗ 1` (`openingWire`). The record
tensorator of a one-letter word with a word `u'`, read in the coordinates of the opened carriers, is the multiplication
map of the openings of the carriers (`wordJtC_eq_jMat`): both are `jt` of the reference and of the passage of the
letter, the record passage being the carrier passage in the coordinates of the word. Since `V Vᴴ ⊗ 1` passes the
multiplication map and fixes `V ⊗ 1`, the record tensorator applied to two wires `V ⊗ 1` is the wire `V ⊗ 1` of the
tensor carrier applied to the comparison of the openings (`wordJtC_mul_wires`).

In the bimodule category: the inverse tensorator of the pullback, the tensor of the opening wire of a letter with a wire
of `u'` and the record tensorator, after the inverse comparison of the openings `OpenedCarrierData.tensorIso`, is a map
`tensorWire` from the pulled tensor carrier into the opened word (`pullHom_tensorWire`) whose matrix is `V ⊗ 1`
(`mat_tensorWire`, `isWire_tensorWire`): the opening wire is monoidal. For the words of a family of opened carriers the
wire of a one-letter word is the wire of its letter (`OpeningWireFamily.wireWord_singleton`), and the wire of a longer
word factors through the comparisons of the openings followed by the tensor wires (`wireWord_cons_eq`).

Between two wires `V ⊗ 1` (`IsWire`) the opening of a natural map of carriers reads as the cut by the support of the
opened completion of the map in the coordinates of the words (`wire_openedHom_wire`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Chains
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
  {m : Matrix R.Reg (R.Reg × R.Reg) ℂ} {η : Matrix R.Reg Unit ℂ}
  {lawsC : SpecialDaggerFrobeniusMatrix m η 1}
  (hm : ∀ i a b, L.complexEmbedding (R.mul i (a, b)) = m i (a, b))
  {r : ℕ} {V : Matrix R.Reg (Fin r) ℂ} {hV : CornerData (regularAlg m lawsC) V}
  {hp : V * Vᴴ ∈ regularAlg m lawsC} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}

variable {D₁ D₂ : OpenedCarrierData lawsC std hV hp} {w₁ : Fin R.letters} {e₁ : Fin (R.letterDim w₁) ≃ D₁.Y}
  {u' : List (Fin R.letters)} (e₂ : WordIdx R.letterDim u' ≃ D₂.Y)

variable (hpass₁ : ∀ y' v u y, L.complexEmbedding (R.passage w₁ (y', v) (u, y)) = D₁.c (e₁ y', v) (u, e₁ y))

variable (hπ : Function.Surjective (openingStarHom laws lawsC hm hV))
  (hη : ∀ i, η i () = R.unitVecC i)

/-! ### Wires `V ⊗ 1` and the readings of opened maps of carriers -/

namespace OpeningWireFamily

variable {laws} {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {Fo : RefFrobenius K'}
  {π : R.refAlgebra laws →⋆ₐ[ℂ] K'} {P : PullSupport (R.refFrobenius laws) Fo π}
  (Wf : OpeningWireFamily laws π P)

end OpeningWireFamily

section Family

variable {ι : Type} {D : ι → OpenedCarrierData lawsC std hV hp} {w : ι → Fin R.letters}
  {e : ∀ i, Fin (R.letterDim (w i)) ≃ (D i).Y}
  (hpass : ∀ i y' v u y, L.complexEmbedding (R.passage (w i) (y', v) (u, y)) = (D i).c (e i y', v) (u, e i y))

end Family

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
