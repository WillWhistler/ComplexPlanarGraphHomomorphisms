module

public import SymPlGH.Evaluation.Odd.Record.PairOneSourceMembers
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointNatural
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointActual
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The action of the comparison code of the second fused letter read along the source (Section 15)

See Section 15.

The pair `[l(R, 1), l(R, −1)]` of the second fused letter is passed by every code as the pair `Wᵛ W` of the first
fused letter read along the unitaries of the grades of its letters (`pairOne_block`). So an action `A` of the
coordinates of the opened word of the comparison code on `Wᵛ W` gives the action on the pair of the second fused letter
read along those unitaries (`openedActOne`), and its parts come from those of `A`:

* `openedActOne_sliceNatural`: from the action square of `A` on `Wᵛ W`, the slices of the action of the comparison
  code of the second fused letter are natural for the passage of every code through the pair and through the code;
* `openedActOne_algebraic`: algebraic entries of `A` give algebraic entries;
* `openedActOne_actualAdj`: when the matrix of `A` in the middle of `Wᵛ W` is a member, the coaction of the adjoint
  slices of the action of the comparison code of the second fused letter is actual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

open scoped Notation.Lp

variable (D) in
/-- **The action on the pair of the second fused letter read along the source** (for Lemma 15.17): an action on
`Wᵛ W` of the coordinates of an opened word, read along the unitaries of the grades of `l(R, 1)` and `l(R, −1)`. -/
abbrev openedActOne {w : List (Fin (Charged.dLetters period))}
    (A : openedIdx S w → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) :
    openedIdx S w → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  fun x => (pairOneSrc (period := period) D)ᴴ * A x * pairOneSrc (period := period) D

/-- **The slices of the action of the comparison code of the second fused letter read along the source are natural**
(Lemma 15.17): for the passage of every code through the pair and through the code, from the action square of
the action on `Wᵛ W` and the source identification of the half-passages of the new codes. -/
theorem openedActOne_sliceNatural {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
    (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (A : openedIdx S (Dt (RNatSort.comp 1)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hsq : ∀ t a c x, passageBlock
      ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a c * A x =
      ∑ h₁, ∑ h₂, ∑ x', (openedCodeOpening Dt L (RNatSort.comp 1)).cable t (x', h₂) (h₁, x) • (A x' *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) h₁ c ⊗ₖ
          passageBlock ((pairRestCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass t) a h₂)))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word →
      Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (hA : Act 1 = openedActOne D A)
    (t : Bool ⊕ (openedNewCodes Dt L).τ) :
    PassReaderNatural ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inr (RNatSort.comp 1))) (placeSlice (openedPointAction Dt L Act 1)) := by
  have hu₂ : (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true
      Degree.negOne)) (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true
        Degree.negOne)) (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, srcMat_unitary M, conjTranspose_one, Matrix.mul_one,
      one_kronecker_one]
  refine openedPointAction_sliceNatural Act 1 (fun s a c x => ?_) t
  rw [hA]
  exact middle_conj _ _ (srcMat_unitary M _) hu₂ (pairOne_block L M hV s) (pairOneFirst_block L M hV s)
    (pairOneRest_block L M hV s) _ _ (hsq s) a c x

/-- **The action on the pair of the second fused letter read along the source has algebraic entries** when the action
on `Wᵛ W` has (Section 15: the source unitaries are algebraic). -/
theorem openedActOne_algebraic {w : List (Fin (Charged.dLetters period))}
    {A : openedIdx S w → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ}
    (hA : ∀ x u v, IsAlgebraic ℚ (A x u v)) : ∀ x u v, IsAlgebraic ℚ (openedActOne D A x u v) := by
  intro x
  have hU : ∀ i j, IsAlgebraic ℚ (pairOneSrc (period := period) D i j) :=
    AlgEntries.kronecker (srcMat_algebraic _) (AlgEntries.kronecker (srcMat_algebraic _) AlgEntries.one)
  exact AlgEntries.mul (AlgEntries.mul (AlgEntries.conjTranspose hU) (hA x)) hU

variable {Xf : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Xf.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Xf.palette.rightOrder}

/-- **The adjoint slices of the action of the comparison code of the second fused letter read along the source are
actual** (Lemma 15.17: the reader and its adjoint are actual) when the matrix of the action on `Wᵛ W` in the middle
of `Wᵛ W` is a member. -/
theorem openedActOne_actualAdj (xfer : FineToLocal D period Xf hl hr) (C : FramedCyclicPresentation D period)
    (positive : 0 < q)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    (A : openedIdx S (Dt (RNatSort.comp 1)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hM : pairMidMatJ S 0 A ∈ (Lp).currentCodeMapBank
      (Fin.append (Fin.append (shores (keptPalWord D period [pairLetterE period 0]))
        (shores (openedKeptWord D period (Dt (RNatSort.comp 1)).word)))
          (shores (keptPalWord D period [pairLetterV period 0])))
      (shores (keptPalWord D period (chargedPair period 0)))
      (Fin.append (Fin.append (currents (keptPalWord D period [pairLetterE period 0]))
        (currents (openedKeptWord D period (Dt (RNatSort.comp 1)).word)))
          (currents (keptPalWord D period [pairLetterV period 0])))
      (currents (keptPalWord D period (chargedPair period 0)))
      (orderedProductChart (orderedProductChart (chargedWordChart D period
        [pairLetterE period 0]) (openedKeptChart S (Dt (RNatSort.comp 1)).word))
          (chargedWordChart D period [pairLetterV period 0]))
      (pairPinChart D period 0))
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word →
      Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) (hA : Act 1 = openedActOne D A) :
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
  have h₁ := pairOneSrc_mid_mem (S := S) xfer C positive conj keep hM
  have e := midMat_conj A (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true
      Degree.one)) (Charged.isKeptD_one period true)))
    (srcMat D (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true)) ⊗ₖ (1 : Matrix Unit Unit ℂ))
  refine openedPointAction_actualAdj xfer C positive conj keep L 1 Act ?_
  rw [hA]
  refine (congrArg (fun T => T ∈ (Lp).currentCodeMapBank _ _ _ _ _ _) e).mpr h₁

end SymPlGH.Evaluation.Odd.Record
