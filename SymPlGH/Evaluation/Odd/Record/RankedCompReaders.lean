module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.CarriedFibreScalar

/-!
# Ranked readers of the comparison codes from readers whose points have one rank (Lemma 15.17)

Lemma 15.17 (the readers of the fused letters: the projections of the points of `J`),
Lemma 15.17 (the rank `d_B` of a point of `J`), Lemma 15.17.

Readers of the comparison codes (`CompReaders`) whose projections of the points all have trace `d`, the passage of each
comparison code through the carrier of its pair being scalar on the points with blocks summing to the identity over the
input point, are ranked readers of rank `d` (`CompReaders.toRanked`): the carried fibres have the trace of the points
(`ComplexRecordData.trace_carriedFibre_of_scalar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open ComplexRecordData (carriedFibre codeBlock trace_carriedFibre_of_scalar)
open scoped Kronecker

/-- **Ranked readers from readers whose points have one rank** (Lemma 15.17): if every projection of a
point of the readers of the comparison codes has trace `d`, and the passage of each comparison code through the carrier
of its pair is scalar on the points, `B_(x'x) = t_(x'x) I`, with blocks summing to the identity over the input point,
then the readers are ranked of rank `d`, with given positions of the points and copies of the points of the code of
the centre cutting the projections at the positions. -/
def CompReaders.toRanked {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} (J : CompReaders Dt L) (d : ℕ)
    (hrankL : ∀ j x, ((J.reader j).proj x).trace = d)
    (t : ∀ j, (Dt (RNatSort.comp j)).code.H → (Dt (RNatSort.comp j)).code.H → ℂ)
    (hsc : ∀ j x' x, codeBlock ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
      (Sum.inr (RNatSort.comp j))) x' x = t j x' x • (1 : Matrix _ _ ℂ))
    (hrow : ∀ j x', ∑ x, codeBlock ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass
      (Sum.inr (RNatSort.comp j))) x' x = 1)
    (posL posR : ∀ j, (Dt (RNatSort.comp j)).code.H → (Dt RNatSort.centre).code.H)
    (copyL copyR : (Dt RNatSort.centre).code.H → Matrix (Fin q) (Fin q) ℂ)
    (hdiagL : ∀ j x k, (copyL k ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * (J.reader j).proj x =
      if k = posL j x then (J.reader j).proj x else 0)
    (hdiagR : ∀ j x k, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (copyR k ⊗ₖ (1 : Matrix Unit Unit ℂ))) *
      (J.reader j).proj x = if k = posR j x then (J.reader j).proj x else 0) :
    RankedReaders Dt L d where
  toCompReaders := J
  rankL := hrankL
  rankR j x := trace_carriedFibre_of_scalar _ (t j) (hsc j) (hrow j) _ _ (hrankL j) x
  posL := posL
  posR := posR
  copyL := copyL
  copyR := copyR
  hdiagL := hdiagL
  hdiagR := hdiagR

end SymPlGH.Evaluation.Odd.Record
