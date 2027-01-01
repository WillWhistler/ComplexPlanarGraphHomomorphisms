module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointGramRays
public import SymPlGH.Evaluation.Odd.Codes.GramScalarCount
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The scalar of the Gram of the passed slices of a comparison code (Section 15)

Lemma 15.17 (the count `d_B dim J = q²`), Lemma 15.17 (the reader and its adjoint are
actual), Lemma 15.17 (the right trace of a point is the counit times `d_B`), Section 13 (the powers rule).

For the action of the points of a comparison code realized in an opened word (`openedPointAction`), with `R` the
flattened passed slices (`famGramCols`), the Gram of the slices is `c • kerProj R` (`openedPointAction_gram_eq_smul`,
from the actual adjoint slices) and `c · rank R = q²` (`openedPointAction_gramScalar_mul_rank`). The scalar is the
count constant `d` as soon as `d · rank R = q²` (`openedPointAction_gramScalar_eq_of_rankCount`), or as soon as one
live point has trace `d` times its counit (`openedPointAction_gramScalar_eq_of_counitWitness`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

/-- **The Gram of the passed slices of a comparison code is a multiple of the support of the flattened slices**
(for Lemma 15.17): from the actual coaction of the adjoint slices, at finite raw type. -/
theorem openedPointAction_gram_eq_smul (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (j : Fin 2)
    (hactualAdj : (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period j)) y => (placeSlice (openedPointAction Dt L Act j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)
        (pairPinChart D period j))) :
    ∃ c : ℂ, famGram (placeSlice (openedPointAction Dt L Act j)) =
      c • kerProj (famGramCols (placeSlice (openedPointAction Dt L Act j))) :=
  famGram_eq_smul_cols _ (openedPointAction_famGram_finitePowerRays C finite conj keep Act j hactualAdj)

end SymPlGH.Evaluation.Odd.Record
