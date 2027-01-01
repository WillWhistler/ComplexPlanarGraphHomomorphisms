module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRankedReaders
public import SymPlGH.Evaluation.Odd.Record.CompJPointAction
public import SymPlGH.Evaluation.Odd.Fine.CopiesSwap
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# Ranked readers at the places from the action of the comparison codes on the pair (Lemma 15.17)

Lemma 15.17 (the action of the opened `J` on the pair through the passed partition of the actions of its
points, read at the places of the frame; the rank `d_B`), Lemma 15.16 (the passage is the identity on the copy),
Lemma 13.19.

The places of the frame pass the opened strand literally (`placesPass`, the exchange of the places with the strand):
the blocks are the identity at equal places and zero otherwise. With positions of the places at centre points and
copies of the centre points on the two letters of the pair under which each place sits at its positions, ranked
readers at the places come from the counit form of the action (`OpenedCompReaders.toRankedLiteral`).

At a family of codes realized in opened words, the action of each comparison code on its pair is the action matrix of
the passed partition of the actions of its points (`CodeOpening.pointAction` at `openedCodeOpening`); with the action
square of the points, a natural dagger action by slices, the counit form of the traces and the coaction of the
adjoint slices actual, this gives ranked readers at the places (`openedRankedReadersOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker
open ComplexRecordData (carriedFibre codeBlock)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

/-- The blocks of the exchange of a strand with a set of places are the identity at equal places, zero otherwise. -/
theorem codeBlock_swapMat {X Z : Type} [DecidableEq X] [DecidableEq Z] (x' x : X) :
    codeBlock (Fine.swapMat X Z) x' x = if x' = x then (1 : Matrix Z Z ℂ) else 0 := by
  ext z z'
  by_cases h : x' = x
  · subst h
    simp [codeBlock, Fine.swapMat, Matrix.one_apply]
  · simp [codeBlock, Fine.swapMat, h]

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R : Cd.FrameResolution k}

/-- **The literal passage of the places through the opened strand** (Lemma 15.16): the exchange of the places with
the strand. -/
abbrev placesPass (Cd : (openedNewCodes Dt L).family.Coords) (k : ℕ) (j : Fin 2) :
    Matrix ((Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ×
      Cd.X (Sum.inr (RNatSort.comp j))) (Cd.X (Sum.inr (RNatSort.comp j)) ×
        (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))) ℂ :=
  Fine.swapMat (Cd.X (Sum.inr (RNatSort.comp j)))
    (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))

/-- **Ranked readers at the places from the counit form of the action, with the places passing literally**
(Lemmas 15.16 and 15.17): positions `posL`, `posR` of the places at centre points and copies `copyL`,
`copyR` of the centre points on the two letters of the pair, each place sitting under the copies at its positions. -/
def OpenedCompReaders.toRankedLiteral (J : OpenedCompReaders Dt L R) {Zc : Type} [Fintype Zc] [DecidableEq Zc]
    (d : ℕ)
    (htr : ∀ j h, (placeSlice (J.ρ j) h).trace =
      d * star (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η h ()))
    (posL posR : ∀ j, Cd.X (Sum.inr (RNatSort.comp j)) → Zc) (copyL copyR : Zc → Matrix (Fin q) (Fin q) ℂ)
    (hdiagL : ∀ j x c, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (copyL c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) *
      R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x =
        if c = posL j x then R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x else 0)
    (hdiagR : ∀ j x c, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
      (copyR c ⊗ₖ (1 : Matrix Unit Unit ℂ)))) * R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x =
        if c = posR j x then R.openedProj (Sum.inr (RNatSort.comp j)) (J.ρ j) x else 0) :
    OpenedRankedReaders Dt L R (placesPass (period := period) Cd k) Zc d :=
  J.toRanked (placesPass Cd k) d htr (fun _ x' x => if x' = x then 1 else 0)
    (fun j x' x => by rw [codeBlock_swapMat]; split_ifs <;> simp)
    (fun j x' => by simp only [codeBlock_swapMat]; rw [Finset.sum_ite_eq]; simp)
    posL posR copyL copyR hdiagL hdiagR

/-- **The action of a comparison code realized in an opened word on its pair**: the action matrix of the passed
partition of the actions `Act` of its points (Lemma 15.17). -/
abbrev openedPointAction (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (j : Fin 2) :
    Matrix (Fin q × (Fin q × Unit)) ((Dt (RNatSort.comp j)).code.H × (Fin q × (Fin q × Unit))) ℂ :=
  (openedCodeOpening Dt L (RNatSort.comp j)).pointAction j (Act j)

/-- **The actions of the comparison codes realized in opened words, with their places** (Lemma 15.17): from the actions
of the points with algebraic entries, a natural dagger action by slices with an actual coaction of the adjoint
slices. -/
def openedCompReadersOf (R : Cd.FrameResolution k)
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (actAlg : ∀ j w u v, IsAlgebraic ℚ (Act j w u v))
    (hactualAdj : ∀ j, (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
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
        (pairPinChart D period j)))
    (hρ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
      (openedPointAction Dt L Act j)) :
    OpenedCompReaders Dt L R where
  ρ := openedPointAction Dt L Act
  algebraic j u v := (openedCodeOpening Dt L (RNatSort.comp j)).pointTheta_algebraic j (actAlg j) v.1 u v.2
  actualAdj := hactualAdj
  hρ := hρ

/-- **Ranked readers at the places from the actions of the points** (Lemmas 15.16 and 15.17): the readers of
`openedCompReadersOf`, ranked with the places passing literally, positions of the places at centre points and copies
of the centre points on the two letters of the pair. -/
def openedRankedReadersOf (R : Cd.FrameResolution k)
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (actAlg : ∀ j w u v, IsAlgebraic ℚ (Act j w u v))
    (hactualAdj : ∀ j, (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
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
        (pairPinChart D period j)))
    (hρ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction
      (openedPointAction Dt L Act j))
    {Zc : Type} [Fintype Zc] [DecidableEq Zc] (d : ℕ)
    (htr : ∀ j h, (placeSlice (openedPointAction Dt L Act j) h).trace =
      d * star (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η h ()))
    (posL posR : ∀ j, Cd.X (Sum.inr (RNatSort.comp j)) → Zc) (copyL copyR : Zc → Matrix (Fin q) (Fin q) ℂ)
    (hdiagL : ∀ j x c, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (copyL c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) *
      R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x =
        if c = posL j x then R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x else 0)
    (hdiagR : ∀ j x c, ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
      (copyR c ⊗ₖ (1 : Matrix Unit Unit ℂ)))) *
        R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x =
        if c = posR j x then R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x else 0) :
    OpenedRankedReaders Dt L R (placesPass (period := period) Cd k) Zc d :=
  (openedCompReadersOf R Act actAlg hactualAdj hρ).toRankedLiteral d htr posL posR copyL copyR hdiagL hdiagR

end SymPlGH.Evaluation.Odd.Record
