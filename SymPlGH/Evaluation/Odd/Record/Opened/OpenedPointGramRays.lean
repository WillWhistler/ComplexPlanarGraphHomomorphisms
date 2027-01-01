module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlaceGramRays
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The Gram of the passed slices of a comparison code has finitely many power rays (Section 15)

Section 13 (the powers rule), Lemma 15.17.

For the action of the points of a comparison code realized in an opened word (`openedPointAction`), whose adjoint
slices are a member from the pair to the opened word beside the pair (the field `hactualAdj` of the readers of the
cell), the Hilbert–Schmidt Gram of the slices has finitely many power rays at finite raw type
(`openedPointAction_famGram_finitePowerRays`): the input `hfin` of `famGram_eq_smul_live` at the passed slices.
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

/-- **The Gram of the passed slices of a comparison code has finitely many power rays** (for
Lemma 15.17): from the actual coaction of the adjoint slices, at finite raw type. -/
theorem openedPointAction_famGram_finitePowerRays (C : FramedCyclicPresentation D period)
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
    FinitePowerRays (famGram (placeSlice (openedPointAction Dt L Act j))) :=
  placeGram_finitePowerRays_of_pair C finite conj keep (Dt (RNatSort.comp j)).word (Dt (RNatSort.comp j)).embIso j
    (openedPointAction Dt L Act j) hactualAdj

end SymPlGH.Evaluation.Odd.Record
