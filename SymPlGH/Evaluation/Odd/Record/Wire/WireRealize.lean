module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireUnit
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftRealizeNatural

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readings of the opened maps of carriers on the words of the opened carriers

Lemma 13.19 (the opening of a natural map of carriers), Lemmas 15.16 and 15.17.

For the letters with wires of a family of opened carriers at a component (`openingWireFamily`), suppose the wire of a
word factors through a unitary isomorphism `Φ` of its chain word with an opened carrier, followed by a wire `V ⊗ 1`
(`IsWire`); the words of one letter, the empty word and the extensions by a letter have such factorizations
(`wireWord_singleton`, `wireWord_nil_eq`, `wireWord_cons_eq`). Then the opening of a natural map `f` of the carriers,
transported to the chain words by the isomorphisms, reads on the record words as the cut by the support of the opened
completion of `f` in the coordinates of the words (`realize_openedHom`, `creal_openedHom`).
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
  {ι : Type} {D : ι → OpenedCarrierData lawsC std hV hp} {w : ι → Fin R.letters}
  {e : ∀ i, Fin (R.letterDim (w i)) ≃ (D i).Y}
  (hpass : ∀ i y' v u y, L.complexEmbedding (R.passage (w i) (y', v) (u, y)) = (D i).c (e i y', v) (u, e i y))
  (hη : ∀ i, η i () = R.unitVecC i) (hπ : Function.Surjective (openingStarHom laws lawsC hm hV))

/-- **The chain word of a pair of letters as the opened tensor carrier**: the right unitor on the second letter and the
comparison of the openings. -/
def pairIso (i j : ι) (c₃ hc passMul pass) :
    (openingWireFamily laws lawsC hm D w e hpass hη).chainWord [i, j] ≅
      (OpenedCarrierData.tensor (D i) (D j) c₃ hc passMul pass).letter :=
  MonoidalCategory.tensorIso (Iso.refl (D i).letter) (ρ_ (D j).letter) ≪≫
    OpenedCarrierData.tensorIso (D i) (D j) c₃ hc passMul pass

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
