module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidSliceZero
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsSliceRHSOne
public import SymPlGH.Evaluation.Odd.Record.CompJSourcePair
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The slice identity of the middle action of the legs of a chart at the second fused letter (Lemma 15.17)

Lemmas 13.19, 15.16 and 15.17.

At the second fused letter the action of the comparison code by the legs is the pin-moved action read along the unitary
`u` of the pair (the source identification, Lemma 15.16), and the passage of the code through the first letter of the
pair `1` is its half-passage through the right carrier of the last kept grade. When `u` carries that passage to the
half-passage through the left carrier `W_(N−1)` (`hS`), the slices of the action read along `u` are those of the
pin-moved action passed through `W_(N−1)` (`conj_slices`), and their adjoints are the cup-weighted slices
(`conj_dagger`). So the action in the middle of the legs at the pin `t`, read on the cup-weighted state of the second
comparison code moved through `Wᵛ`, is `(r / c)` times the head slices at `t` times the adjoint slice at `z` of the
action at the second fused letter read along `u` (`RNatCell.legsMidSlice_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.PosEY


omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- A unitary on the first letter conjugates a block read along it back. -/
theorem srcPair_conj_block (s₁ s₂ T : Matrix (Fin q) (Fin q) ℂ) (h₁ : s₁ * s₁ᴴ = 1) (h₂ : s₂ * s₂ᴴ = 1) :
    (s₁ ⊗ₖ (s₂ ⊗ₖ (1 : Matrix Unit Unit ℂ))) * ((s₁ᴴ * T * s₁) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        (s₁ ⊗ₖ (s₂ ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ =
      T ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, h₂, Matrix.one_kronecker_one]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [h₁, Matrix.one_mul, Matrix.mul_assoc, h₁, Matrix.mul_one]

variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

/-- **The unitary of the second pair carries the passage of a new code through its first letter to the
half-passage through `W_(N−1)`** (Lemmas 15.16 and 15.17): the hypothesis `hS` of `RNatCell.legsMidSlice_one`. -/
theorem pairOneSrc_conj_pass (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m)) (t₀ : RNatSort)
    (y c' : ((openedNewCodes Dt L).family.code (Sum.inr t₀)).H) :
    pairOneSrc (period := period) D *
      (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
        (Sum.inr t₀)) y c' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        (pairOneSrc (period := period) D)ᴴ =
      passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass t₀) y c' ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  have h1 := pairOneFirst_block L M hV (Sum.inr t₀) y c'
  have h0 : passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inr t₀)) y c' =
      passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass t₀) y c' :=
    congrArg (fun T => passageBlock T y c') (pairFirst_zero_passN (openedNewCodes Dt L) t₀)
  rw [h1, h0]
  exact srcPair_conj_block _ _ _ (srcMat_unitary M _) (srcMat_unitary M _)

/-- **The slice identity of the middle action of the legs of a chart at the second fused letter**
(Lemmas 15.16 and 15.17). -/
theorem legsMidSlice_one {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y (H ⊗ H)) {c : ℂ} (hc : c ≠ 0)
    (hχ : χ.hom ∈ (EActY).actual) (hH : cellWireWords Y H)
    (hz : (AlphY).realize (cellLegL Y χ).hom ≫ lact (PosEY) _ = (AlphY).realize (cellLegL Y χ).hom)
    (hρ : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).PlaceAction
      (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 1))
    (hu1 : pairOneSrc (period := period) D * (pairOneSrc (period := period) D)ᴴ = 1)
    (hu2 : (pairOneSrc (period := period) D)ᴴ * pairOneSrc (period := period) D = 1)
    (hS : ∀ y c', pairOneSrc (period := period) D *
      (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
        (Sum.inr (RNatSort.comp 1))) y c' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        (pairOneSrc (period := period) D)ᴴ =
      passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 1)) y c' ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))
    (r : ℂ) (t : oneSlotPt S) (z : (Dt (RNatSort.comp 1)).code.H) :
    ∑ t', ∑ w : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (H ⊗ H)),
      ∑ p : (Dt (RNatSort.comp 1)).code.H × (Dt (RNatSort.comp 1)).code.H,
        (r * ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).cup p.1 p.2 *
          (Dt (RNatSort.comp 1)).emb (cast (congrArg (openedIdx S) (hw 1)).symm (t', w)) p.2) •
        (cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (t, w) *
          (((cellWvPinBlock Y t' t)ᴴ *
            (passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 1))
              p.1 z)ᴴ) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) =
      (r / c) • ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) t.1)ᴴ *
        (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) t.2)ᴴ *
        (pairOneSrc (period := period) D *
          placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 1) z *
          (pairOneSrc (period := period) D)ᴴ)ᴴ) := by
  have hTL := ((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).laws (RNatSort.comp 1)
  have hSL : ∀ s w, ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) t.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) t.2)ᴴ) *
        cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (s, w) =
      if s = t then cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (t, w) else 0 := fun s w =>
    headSlices_mul_cellMidAct Y L hH hH (cellLegR_actual Y hχ) (cellLegL_actual Y hχ) hz t s w
  have hθ0 := conj_slices (pairOneSrc (period := period) D) hu1 hu2
    (fun c' => placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 1) c')
    (fun x : openedIdx S (Dt (RNatSort.comp 1)).word => ∑ s,
      cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (s, (cast (congrArg (openedIdx S) (hw 1)) x).2) *
        ((cellWvPinBlock Y (cast (congrArg (openedIdx S) (hw 1)) x).1 s)ᴴ ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)))
    (fun x y => (Dt (RNatSort.comp 1)).emb x y)
    (fun y c' => passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
        (Sum.inr (RNatSort.comp 1))) y c' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))
    (fun y c' => passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass
      (RNatSort.comp 1)) y c' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) hS c
    (fun c' => placeSlice_legsPointAction_one Y L χ hw c hχ c')
  have hθ : ∀ c', pairOneSrc (period := period) D *
      placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 1) c' *
        (pairOneSrc (period := period) D)ᴴ =
      ∑ y, (∑ x : openedIdx S (keptWord Y (H ⊗ H)),
        (Dt (RNatSort.comp 1)).emb (cast (congrArg (openedIdx S) (hw 1)).symm x) y • (c • ∑ s,
          cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (s, x.2) *
            ((cellWvPinBlock Y x.1 s)ᴴ ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)))) *
        (passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 1)) y c' ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
    intro c'
    refine (hθ0 c').trans ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    refine congrArg (fun M => M * (passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass
      (RNatSort.comp 1)) y c' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) ?_
    exact Fintype.sum_equiv (Equiv.cast (congrArg (openedIdx S) (hw 1))) _ _ fun x => by
      simp only [Equiv.cast_apply, cast_cast, cast_eq]
  have hdag := conj_dagger (pairOneSrc (period := period) D)
    (fun c' => placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 1) c')
    (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).cup) z (hρ.dagger z)
  have e := midSlice_cup_dagger (fun s w => cellMidAct Y (cellLegR Y χ) (cellLegL Y χ) (s, w)) (cellWvPinBlock Y)
    (fun x y => (Dt (RNatSort.comp 1)).emb (cast (congrArg (openedIdx S) (hw 1)).symm x) y)
    (fun t => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) t.1)ᴴ *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) t.2)ᴴ) t hSL
    (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).cup)
    (fun a b => passageBlock (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 1))
      a b)
    (FrobPassLaws.cup_adj_blocks hTL)
    (fun c' => pairOneSrc (period := period) D *
      placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt χ hw j x) 1) c' *
        (pairOneSrc (period := period) D)ᴴ) hc hθ z hdag r
  exact e

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- A block read along a unitary on the first letter is the block beside the identity read along the pair unitary. -/
theorem srcPair_read_block (s₁ s₂ B : Matrix (Fin q) (Fin q) ℂ) (h₂ : s₂ᴴ * s₂ = 1) :
    (s₁ᴴ * B * s₁) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) =
      (s₁ ⊗ₖ (s₂ ⊗ₖ (1 : Matrix Unit Unit ℂ)))ᴴ * (B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        (s₁ ⊗ₖ (s₂ ⊗ₖ (1 : Matrix Unit Unit ℂ))) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    Matrix.one_mul, h₂, Matrix.one_kronecker_one]

/-- **The head slices of the two old codes on the second fused letter are those on the first read along the unitary
of the pair** (Lemmas 15.16 and 15.17). -/
theorem headSlices_one (M : pair.ShoreMatrices C finite S.charts)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m)) (t : oneSlotPt S) :
    (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 1) t.1)ᴴ *
        (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 1) t.2)ᴴ =
      (pairOneSrc (period := period) D)ᴴ *
        ((placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) t.1)ᴴ *
          (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) t.2)ᴴ) *
        pairOneSrc (period := period) D := by
  have e : ∀ (o : Bool) (h : S.outer.X o),
      placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o 1) h =
        (pairOneSrc (period := period) D)ᴴ *
          placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o 0) h *
          pairOneSrc (period := period) D := by
    intro o h
    have hb := pairOneFirst_block L M hV (Sum.inl o) (copiedPt S o) h
    have h1 := placeSlice_copyRowAction (Z := Fin q × Unit)
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass (Sum.inl o))
      (copiedPt S o) h
    have h0 := placeSlice_copyRowAction (Z := Fin q × Unit)
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inl o))
      (copiedPt S o) h
    refine h1.trans ((congrArg (fun B => B ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) hb).trans ?_)
    refine (srcPair_read_block _ (srcMat D (Charged.keptGradeOf period
      (Charged.chargeOf period (Charged.dletter period true Degree.negOne)) (Charged.isKeptD_negOne period true))) _
      (srcMat_iso M _)).trans ?_
    exact congrArg (fun B => (pairOneSrc (period := period) D)ᴴ * B * pairOneSrc (period := period) D) h0.symm
  rw [e, e, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  have hu := pairOneSrc_unitary (S := S) M
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pairOneSrc (period := period) D) (pairOneSrc (period := period) D)ᴴ, hu, Matrix.one_mul]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
