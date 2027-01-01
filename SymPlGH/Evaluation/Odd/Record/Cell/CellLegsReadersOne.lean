module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsReadersZero
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointActionOne
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The parts of the action of the comparison code of the second fused letter from the legs of a chart (Lemma 15.17)

Lemma 15.16 (the source identification),
Lemma 15.17.

When the comparison code of the second fused letter acts by the action with the pin moved of the legs of an actual chart
carrying its slot conjugates, read along the source on the pair of the second fused letter (`openedActOne` of
`cellPinActOn` of `cellLegR`, `cellLegL`), with every new code realized and bridged: the action on `Wᵛ W` has the action
squares with the cables of the opened word of the comparison code of the second fused letter
(`RNatCell.cellLegsOn_hAct_one`), so the slices of the action are natural (`RNatCell.cellLegsOne_sliceNatural`), its
entries are algebraic (`RNatCell.cellLegsOne_algebraic`) and the coaction of its adjoint slices is actual
(`RNatCell.cellLegsOne_actualAdj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Kronecker
open SymPlGH.Even.Record (PassReaderNatural)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.Lp Notation.LObjY Notation.EActY Notation.AlphY

variable {Y} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {H : Detectors.Alpha.AWords (LObjY)}
  {χ : H ⟶ cellW Y ⊗ cellWv Y}

/-- **The action squares of the action with the pin moved of the legs of a chart at the opened word of the comparison
code of the second fused letter** (Lemma 15.17): on the pair `Wᵛ W`, with the cables of that opened word. -/
theorem cellLegsOn_hAct_one (hχ : χ.hom ∈ (EActY).actual) (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom))
    (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t)) (hbr : ∀ t, RealizedBridge Y (Xr t))
    (hw : (Dt (RNatSort.comp 1)).word = keptWord Y (H ⊗ H)) :
    ∀ t a c x,
      passageBlock ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a c *
        cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ) x =
      ∑ h₁, ∑ h₂, ∑ x', (openedCodeOpening Dt L (RNatSort.comp 1)).cable t (x', h₂) (h₁, x) •
        (cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ) x' *
          (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) h₁
              c ⊗ₖ
            passageBlock ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a
              h₂)) := by
  intro t a c x
  have h := cellPinActOn_hAct_of (L := L) (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) Xr
    (fun t => cellLegs_cutSquare hχ hχE (Xr t) (hbr t)) _ hw t a c x
  cases t <;> exact h

/-- **The slices of the action of the comparison code of the second fused letter by the legs of a chart are natural**
(Lemmas 15.16 and 15.17): for the passage of every code through the pair and through the code, from the action squares
on `Wᵛ W` and the source identification of the half-passages of the new codes. -/
theorem cellLegsOne_sliceNatural (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (hχ : χ.hom ∈ (EActY).actual) (hχE : ConjNatE (Y := Y) ((AlphY).realize χ.hom))
    (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t)) (hbr : ∀ t, RealizedBridge Y (Xr t))
    (hw : (Dt (RNatSort.comp 1)).word = keptWord Y (H ⊗ H))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hA : Act 1 = openedActOne D (cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ)))
    (t : Bool ⊕ (openedNewCodes Dt L).τ) :
    PassReaderNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp 1))) (placeSlice (openedPointAction Dt L Act 1)) :=
  openedActOne_sliceNatural Y.M hV _ (cellLegsOn_hAct_one hχ hχE Xr hbr hw) Act hA t

/-- **The entries of the action of the comparison code of the second fused letter by the legs of a chart are
algebraic** (Section 15). -/
theorem cellLegsOne_algebraic (hχ : χ.hom ∈ (EActY).actual) (hw : (Dt (RNatSort.comp 1)).word = keptWord Y (H ⊗ H))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hA : Act 1 = openedActOne D (cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ))) :
    ∀ w u v, IsAlgebraic ℚ (Act 1 w u v) := by
  rw [hA]
  exact openedActOne_algebraic (cellPinActOn_algebraic (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) hw)

/-- **The matrix of the action with the pin moved in the middle of the pair of the first fused letter is a member**, on
the letters `l(L, −1)`, `l(L, 1)` of the pair spelled as the letters of the pair (`pairLetterE`, `pairLetterV`,
`chargedPair`, `pairPinChart`). -/
theorem cellPinActOn_midMatJ_mem {w : List (Fin (Charged.dLetters period))} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual)
    (hl : l.hom ∈ (EActY).actual) (hw : w = keptWord Y (X₁ ⊗ X₂)) :
    pairMidMatJ S 0 (cellPinActOn Y hw r l) ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (keptPalWord D period [pairLetterE period 0]))
        (shores (openedKeptWord D period w)))
          (shores (keptPalWord D period [pairLetterV period 0])))
      (shores (keptPalWord D period (chargedPair period 0)))
      (Fin.append (Fin.append (currents (keptPalWord D period [pairLetterE period 0]))
        (currents (openedKeptWord D period w)))
          (currents (keptPalWord D period [pairLetterV period 0])))
      (currents (keptPalWord D period (chargedPair period 0)))
      (orderedProductChart (orderedProductChart (chargedWordChart D period
        [pairLetterE period 0]) (openedKeptChart S w))
          (chargedWordChart D period [pairLetterV period 0]))
      (pairPinChart D period 0) := by
  have hM := cellPinActOn_midMat_mem hr hl hw
  exact hM

/-- **The coaction of the adjoint slices of the action of the comparison code of the second fused letter by the legs
of a chart is actual** (Lemma 15.17: a reader and its adjoint are actual). -/
theorem cellLegsOne_actualAdj (hχ : χ.hom ∈ (EActY).actual) (hw : (Dt (RNatSort.comp 1)).word = keptWord Y (H ⊗ H))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hA : Act 1 = openedActOne D (cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ))) :
    (fun (cy : (Dt (RNatSort.comp 1)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period 1)) y => (placeSlice (openedPointAction Dt L Act 1) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period 1)))
      (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp 1)).word)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period 1))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period 1)))
      (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp 1)).word)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period 1))))
      (pairPinChart D period 1)
      (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp 1)).word * (Dt (RNatSort.comp 1)).emb)
        (pairPinChart D period 1)) := by
  have hM := cellPinActOn_midMatJ_mem (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) hw
  have h := openedActOne_actualAdj (L := L) Y.xfer C Y.positive Y.conj Y.keep
    (cellPinActOn Y hw (cellLegR Y χ) (cellLegL Y χ)) hM Act hA
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
