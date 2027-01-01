module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLegForm
public import SymPlGH.Evaluation.Odd.Record.CarriedHeadsLetterTwo
public import SymPlGH.Evaluation.Odd.Record.CarriedCancelJ
public import SymPlGH.Evaluation.Odd.Record.HeadBlocksPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPinBlocks
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMidSliceOne
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsMate
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right head weights at the cell from the left ones (Lemma 15.17, the opposite and the right trace)

See Lemma 15.17.

At a cell, the left head weights `W^L` of a joint head `(p_L, p_R)` read the joint traces of the slices of the scaled
legs, `tr(ρ_h B^R B^L) = d_B conj(W^L_h)`, and the right head weights `W^R_h = tr(C^L C^R C_h) / d_B` the carried
traces. The slices are the passed partition `Σ_k Q_k (S_(kh) ⊗ 1)` and the carried fibres `Σ_k (1 ⊗ conj S_(kh) ⊗ 1)
Q_kᴴ` (`openedPointAction_slice_passed`, `openedPointAction_carried_cancel`), the middle `Q_k` has the leg form
`c Σ E X ⊗ Xᵀ` (`middleAction_pinLegForm`), the joint head block is the pin block `D` of `Wᵛ` beside the identity and
the carried head block is `1 ⊗ Dᵀ` (`headBlock_zero_eq_headPinBlock`, `carriedHeads_eq_onLetterTwo`). At the second
fused letter all of these are read along the unitary of the pair (`pairOneSrc_conj_pass`, `cellLegsAct_one_eq`,
`pairOneSrc_mate`). So for two inclusions `f`, `g` of a centre natural for the first passage, with the common middle
contraction and a common product, idempotence of `W^L` gives idempotence of `W^R` (`cellRightWeight_idem_zero`,
`cellRightWeight_idem_one`, by `ComplexRecordData.right_of_slices`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

/-- The adjoint of a matrix on the second letter, transposed. -/
theorem mateLetter_conjTranspose {A : Type} [Fintype A] [DecidableEq A] (M : Matrix A A ℂ) :
    (ComplexRecordData.mateLetter M)ᴴ =
      (1 : Matrix A A ℂ) ⊗ₖ (M.map star ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  have e : (Mᵀ)ᴴ = M.map star := by
    ext a b
    rfl
  simp only [ComplexRecordData.mateLetter, ComplexRecordData.padLetter, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, e]

/-- A matrix on the second letter is the mate of the same matrix on the first. -/
theorem mateLetter_eq_pairMate {A : Type} [Fintype A] [DecidableEq A] (M : Matrix A A ℂ) :
    ComplexRecordData.mateLetter M = pairMate (M ⊗ₖ (1 : Matrix (A × Unit) (A × Unit) ℂ)) :=
  (pairMate_kron_one M).symm

/-- **Conjugation by a unitary with adjoint mate commutes with the mate.** -/
theorem pairMate_unitary_conj {A : Type} [Fintype A] [DecidableEq A] (U M : Matrix (A × (A × Unit)) (A × (A × Unit)) ℂ)
    (hU : pairMate U = Uᴴ) : U * pairMate M * Uᴴ = pairMate (U * M * Uᴴ) := by
  rw [pairMate_mul, pairMate_mul, pairMate_conjTranspose, hU, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- The middle action of conjugated actions is the conjugated middle action. -/
theorem middleAction_conj2 {Xc Hc Y₁ Y₂ : Type} [Fintype Xc] [Fintype Y₁] [Fintype Y₂] (emb : Matrix Xc Hc ℂ)
    (A : Xc → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (V U : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (k : Hc) :
    middleAction emb (fun x => V * A x * U) k = V * middleAction emb A k * U := by
  unfold middleAction
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- A product of two self-adjoint blocks, conjugated, is the transpose of the reversed product. -/
theorem map_star_mul_herm {A : Type} [Fintype A] {B₁ B₂ : Matrix A A ℂ} (h₁ : B₁ᴴ = B₁) (h₂ : B₂ᴴ = B₂) :
    (B₁ * B₂).map star = (B₂ * B₁)ᵀ := by
  have e : (B₁ * B₂).map star = ((B₁ * B₂)ᴴ)ᵀ := by
    ext a b
    rfl
  rw [e, Matrix.conjTranspose_mul, h₁, h₂]

/-- The conjugate of a block beside the identity is the mate of its adjoint. -/
theorem kron_mapStar_eq_pairMate {A : Type} [Fintype A] [DecidableEq A] (Sb : Matrix A A ℂ) :
    (1 : Matrix A A ℂ) ⊗ₖ (Sb.map star ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      pairMate ((Sb ⊗ₖ (1 : Matrix (A × Unit) (A × Unit) ℂ))ᴴ) := by
  have e : (Sbᴴ)ᵀ = Sb.map star := by
    ext a b
    rfl
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, pairMate_kron_one, e]

/-- Conjugating back along a unitary. -/
theorem unitary_conj_back {W : Type} [Fintype W] [DecidableEq W] (U M : Matrix W W ℂ) (hUU : U * Uᴴ = 1) :
    U * (Uᴴ * M * U) * Uᴴ = M := by
  rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]

/-- Conjugation commutes with the adjoint. -/
theorem unitary_conj_adj {W : Type} [Fintype W] (U M : Matrix W W ℂ) :
    U * Mᴴ * Uᴴ = (U * M * Uᴴ)ᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The passed partition along equal passages. -/
theorem sum_codeBlock_left_congr {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (Q : J → Matrix (A × (A × Unit)) (A × (A × Unit)) ℂ) (p p' : Matrix (A × J) (J × A) ℂ) (hp : p = p') (h : J) :
    ∑ k, Q k * (codeBlock p k h ⊗ₖ (1 : Matrix (A × Unit) (A × Unit) ℂ)) =
      ∑ k, Q k * (codeBlock p' k h ⊗ₖ (1 : Matrix (A × Unit) (A × Unit) ℂ)) := by
  subst hp; rfl

/-- The carried partition along equal passages. -/
theorem sum_codeBlock_carried_congr {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (Q : J → Matrix (A × (A × Unit)) (A × (A × Unit)) ℂ) (p p' : Matrix (A × J) (J × A) ℂ) (hp : p = p') (h : J) :
    ∑ k, ((1 : Matrix A A ℂ) ⊗ₖ ((codeBlock p k h).map star ⊗ₖ (1 : Matrix Unit Unit ℂ))) * (Q k)ᴴ =
      ∑ k, ((1 : Matrix A A ℂ) ⊗ₖ ((codeBlock p' k h).map star ⊗ₖ (1 : Matrix Unit Unit ℂ))) * (Q k)ᴴ := by
  subst hp; rfl

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY



variable {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

set_option maxHeartbeats 1600000 in
/-- **The right head weights at the first fused letter are idempotent from the left ones** (Lemma 15.17, the opposite
and the right trace): with the joint traces of the slices `d_B conj(W^L)`, `W^L` idempotent, and two inclusions
`f`, `g` of a centre natural for the first passage with `E^ᴴ d_i = V f_iᴴ`, a common product and `T₀ f = g`, the
carried weights `W^R_h = tr(C^L C^R C_h) / d_B` are idempotent. -/
theorem cellRightWeight_idem_zero (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (flips : ∀ s, S.outer.PointFlips s (copiedPt S s))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0)
    (pL : ((openedNewCodes Dt L).family.code (Sum.inl false)).H)
    (pR : ((openedNewCodes Dt L).family.code (Sum.inl true)).H)
    (WL : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).H → ℂ)
    (hjS : ∀ h, (placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 0) h *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) pR *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) pL).trace =
      (Y.hostDB : ℂ) * star (WL h))
    (hWL : ∀ g', ∑ h, ∑ h₂, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).m g' (h, h₂) *
      WL h * WL h₂ = WL g')
    {Z : Type} [Fintype Z] [DecidableEq Z] (r : Matrix (Fin q × Z) (Z × Fin q) ℂ)
    (f g : Matrix ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).H Z ℂ)
    (nf : MatrixPassNatural ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
      (Sum.inr (RNatSort.comp 0))) r fᴴ)
    (ng : MatrixPassNatural ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
      (Sum.inr (RNatSort.comp 0))) r gᴴ)
    (V : Matrix (Fine.wordTy (YB) ((CBaseY) (XW))) Z ℂ)
    (h1 : (ComplexRecordData.unitInSecond (pairStateBlock Y (hostWireUnit Y)))ᴴ *
      cellRowE Y (Dt (RNatSort.comp 0)).emb (hw 0) = V * fᴴ)
    (h2 : (ComplexRecordData.unitInFirst (pairStateBlock Y (hostWireUnit Y)))ᴴ *
      cellRowE Y (Dt (RNatSort.comp 0)).emb (hw 0) = V * gᴴ)
    (n : Matrix Z (Z × Z) ℂ)
    (T₀ : Matrix ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).H
      ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).H ℂ) (hT : T₀ * f = g)
    (mf : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).m * (f ⊗ₖ f) = f * n)
    (mg : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).m * (g ⊗ₖ g) = g * n) :
    ∀ g', ∑ h, ∑ h₂, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 0))).m g' (h, h₂) *
        ((carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inl false)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              false 0) g)ᴴ) pL *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inl true)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              true 0) g)ᴴ) pR *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inr (RNatSort.comp 0))) (fun g => (placeSlice (openedPointAction Dt L
              (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 0) g)ᴴ) h).trace / (Y.hostDB : ℂ)) *
        ((carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inl false)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              false 0) g)ᴴ) pL *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inl true)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              true 0) g)ᴴ) pR *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inr (RNatSort.comp 0))) (fun g => (placeSlice (openedPointAction Dt L
              (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 0) g)ᴴ) h₂).trace / (Y.hostDB : ℂ)) =
      (carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inl false)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              false 0) g)ᴴ) pL *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inl true)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              true 0) g)ᴴ) pR *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
            (Sum.inr (RNatSort.comp 0))) (fun g => (placeSlice (openedPointAction Dt L
              (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 0) g)ᴴ) g').trace / (Y.hostDB : ℂ) := by
  have hd0 : (Y.hostDB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hostDB_pos Y).ne'
  have hmag := cellWvB_magic Y
  have hD : (cellWvPinBlock Y (cellPairPt S) (pL, pR))ᴴ = cellWvPinBlock Y (cellPairPt S) (pL, pR) :=
    (hmag.hermitian (cellPairPt S) (pL, pR)).eq
  have hsl : ∀ (o : Bool) (x : ((openedNewCodes Dt L).family.code (Sum.inl o)).H),
      placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o 0) x =
        passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
          (Sum.inl o)) (copiedPt S o) x ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :=
    fun o x => placeSlice_copyRowAction _ _ _
  have hBRL : passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inl true)) (copiedPt S true) pR *
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inl false)) (copiedPt S false) pL = cellWvPinBlock Y (cellPairPt S) (pL, pR) :=
    headBlock_zero_eq_headPinBlock Y L flips hflip (pL, pR)
  have hcomm := ResolvedChargedData.headPassBlocks_comm (Dt := Dt) (L := L) (copiedPt S) flips hflip 0 pL pR
  have hact : (fun x => c • Y.cellLegsAct Dt Y.jHostChartW hw 0 x) = fun x => c • cellPinAct Y
      (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 0)) x) :=
    funext fun x => by rw [cellLegsAct_zero_eq Y Dt hw x]
  have hPF := openedNewCodes_pairFirst_pass Dt L 0 (RNatSort.comp 0)
  refine ComplexRecordData.right_of_slices 1 (by rw [Matrix.conjTranspose_one, Matrix.one_mul])
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inr (RNatSort.comp 0)))
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inr (RNatSort.comp 0)))
    r f g nf ng (middleAction (Dt (RNatSort.comp 0)).emb (fun x => c • Y.cellLegsAct Dt Y.jHostChartW hw 0 x))
    (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) pR *
      placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) pL)
    (carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inl false)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
          false 0) g)ᴴ) pL *
      carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inl true)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
          true 0) g)ᴴ) pR)
    (cellWvPinBlock Y (cellPairPt S) (pL, pR)) hD ?_ ?_ ?_ ?_
    (cellLegRChart Y Y.jHostChartW) (pairStateBlock Y (hostWireUnit Y)) (star (cSY))⁻¹ c
    (cellLegRChart_trace Y) (fun a => cellLegRChart_comm_pinBlock Y a (pL, pR))
    (cellRowE Y (Dt (RNatSort.comp 0)).emb (hw 0)) V h1 h2 ?_ WL _ (Y.hostDB : ℂ) hd0 (Complex.conj_natCast _)
    ?_ ?_ _ n T₀ hT mf mg hWL
  · -- the joint head block
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, hsl, hsl, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hBRL]
  · -- the carried head block
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, carriedHeads_eq_onLetterTwo C finite 0 pL pR,
      hcomm, hBRL, ← transpose_eq_map_star_of_herm hD]
  · intro k h
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  · intro k h
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, mateLetter_conjTranspose]
  · intro k
    rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, hact]
    exact middleAction_pinLegForm Y (Dt (RNatSort.comp 0)).emb (hw 0) c k
  · intro h
    have e := openedPointAction_slice_passed Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 0 h
    have e2 := e.trans (sum_codeBlock_left_congr _ _ _ hPF.symm h)
    refine (congrArg (fun M => Matrix.trace (M * _)) e2.symm).trans ?_
    rw [← Matrix.mul_assoc]
    exact hjS h
  · intro h
    have e := openedPointAction_carried_cancel Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 0 h
    have e2 := e.trans (sum_codeBlock_carried_congr _ _ _ hPF.symm h)
    refine (congrArg (fun M => Matrix.trace (_ * M)) e2.symm).trans ?_
    exact (mul_div_cancel₀ _ hd0).symm

set_option maxHeartbeats 1600000 in
/-- **The right head weights at the second fused letter are idempotent from the left ones** (Lemma 15.17, the opposite
and the right trace): with the joint traces of the slices `d_B conj(W^L)`, `W^L` idempotent, and two inclusions
`f`, `g` of a centre natural for the first passage with `E^ᴴ d_i = V f_iᴴ`, a common product and `T₀ f = g`, the
carried weights `W^R_h = tr(C^L C^R C_h) / d_B` are idempotent. -/
theorem cellRightWeight_idem_one (hw : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ)
    (flips : ∀ s, S.outer.PointFlips s (copiedPt S s))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0)
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (pL : ((openedNewCodes Dt L).family.code (Sum.inl false)).H)
    (pR : ((openedNewCodes Dt L).family.code (Sum.inl true)).H)
    (WL : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).H → ℂ)
    (hjS : ∀ h, (placeSlice (openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 1) h *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 1) pR *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 1) pL).trace =
      (Y.hostDB : ℂ) * star (WL h))
    (hWL : ∀ g', ∑ h, ∑ h₂, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).m g' (h, h₂) *
      WL h * WL h₂ = WL g')
    {Z : Type} [Fintype Z] [DecidableEq Z] (r : Matrix (Fin q × Z) (Z × Fin q) ℂ)
    (f g : Matrix ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).H Z ℂ)
    (nf : MatrixPassNatural (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 1))
      r fᴴ)
    (ng : MatrixPassNatural (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 1))
      r gᴴ)
    (V : Matrix (Fine.wordTy (YB) ((CBaseY) (XW))) Z ℂ)
    (h1 : (ComplexRecordData.unitInSecond (pairStateBlock Y (hostWireUnit Y)))ᴴ *
      cellRowE Y (Dt (RNatSort.comp 1)).emb (hw 1) = V * fᴴ)
    (h2 : (ComplexRecordData.unitInFirst (pairStateBlock Y (hostWireUnit Y)))ᴴ *
      cellRowE Y (Dt (RNatSort.comp 1)).emb (hw 1) = V * gᴴ)
    (n : Matrix Z (Z × Z) ℂ)
    (T₀ : Matrix ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).H
      ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).H ℂ) (hT : T₀ * f = g)
    (mf : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).m * (f ⊗ₖ f) = f * n)
    (mg : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).m * (g ⊗ₖ g) = g * n) :
    ∀ g', ∑ h, ∑ h₂, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).m g' (h, h₂) *
        ((carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
            (Sum.inl false)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              false 1) g)ᴴ) pL *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
            (Sum.inl true)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              true 1) g)ᴴ) pR *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
            (Sum.inr (RNatSort.comp 1))) (fun g => (placeSlice (openedPointAction Dt L
              (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 1) g)ᴴ) h).trace / (Y.hostDB : ℂ)) *
        ((carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
            (Sum.inl false)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              false 1) g)ᴴ) pL *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
            (Sum.inl true)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              true 1) g)ᴴ) pR *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
            (Sum.inr (RNatSort.comp 1))) (fun g => (placeSlice (openedPointAction Dt L
              (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 1) g)ᴴ) h₂).trace / (Y.hostDB : ℂ)) =
      (carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
            (Sum.inl false)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              false 1) g)ᴴ) pL *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
            (Sum.inl true)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
              true 1) g)ᴴ) pR *
          carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
            (Sum.inr (RNatSort.comp 1))) (fun g => (placeSlice (openedPointAction Dt L
              (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 1) g)ᴴ) g').trace / (Y.hostDB : ℂ) := by
  have hd0 : (Y.hostDB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hostDB_pos Y).ne'
  have hmag := cellWvB_magic Y
  have hD : (cellWvPinBlock Y (cellPairPt S) (pL, pR))ᴴ = cellWvPinBlock Y (cellPairPt S) (pL, pR) :=
    (hmag.hermitian (cellPairPt S) (pL, pR)).eq
  have hUU : pairOneSrc (period := period) D * (pairOneSrc (period := period) D)ᴴ = 1 :=
    pairOneSrc_unitary (S := S) Y.M
  have hU : (pairOneSrc (period := period) D)ᴴ * pairOneSrc (period := period) D = 1 := by
    unfold pairOneSrc
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, srcMat_iso Y.M, srcMat_iso Y.M, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hmate : pairMate (pairOneSrc (period := period) D) = (pairOneSrc (period := period) D)ᴴ := pairOneSrc_mate C
  have hsl0 : ∀ (o : Bool) (x : ((openedNewCodes Dt L).family.code (Sum.inl o)).H),
      placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o 0) x =
        passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
          (Sum.inl o)) (copiedPt S o) x ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :=
    fun o x => placeSlice_copyRowAction _ _ _
  have hsl1 : ∀ (o : Bool) (x : ((openedNewCodes Dt L).family.code (Sum.inl o)).H),
      placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o 1) x =
        passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
          (Sum.inl o)) (copiedPt S o) x ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :=
    fun o x => placeSlice_copyRowAction _ _ _
  have hBRL : passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inl true)) (copiedPt S true) pR *
      passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
        (Sum.inl false)) (copiedPt S false) pL = cellWvPinBlock Y (cellPairPt S) (pL, pR) :=
    headBlock_zero_eq_headPinBlock Y L flips hflip (pL, pR)
  have hHD0 : placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) pR *
      placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) pL =
      ComplexRecordData.leftLetter (cellWvPinBlock Y (cellPairPt S) (pL, pR)) := by
    rw [hsl0, hsl0, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hBRL]
  have hone := headSlices_one (L := L) Y.M hV (pL, pR)
  have hHD1 : pairOneSrc (period := period) D *
      (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 1) pR *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 1) pL) *
      (pairOneSrc (period := period) D)ᴴ =
      ComplexRecordData.leftLetter (cellWvPinBlock Y (cellPairPt S) (pL, pR)) := by
    have e : placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 1) pR *
        placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 1) pL =
        (pairOneSrc (period := period) D)ᴴ *
          (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 0) pR *
            placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 0) pL) *
          pairOneSrc (period := period) D := by
      have e0 := congrArg Matrix.conjTranspose hone
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using e0
    rw [e]
    exact (unitary_conj_back _ _ hUU).trans hHD0
  have hBL := (ResolvedChargedData.headPassBlock_proj (Dt := Dt) (L := L) (copiedPt S) false 1 pL).1
  have hBR := (ResolvedChargedData.headPassBlock_proj (Dt := Dt) (L := L) (copiedPt S) true 1 pR).1
  have hact : (fun x => c • Y.cellLegsAct Dt Y.jHostChartW hw 1 x) = fun x => (pairOneSrc (period := period) D)ᴴ *
      (c • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
        (cast (congrArg (openedIdx S) (hw 1)) x)) * pairOneSrc (period := period) D :=
    funext fun x => cellLegsAct_one_eq Y Dt hw c x
  have hconjS : ∀ (k : ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp 1))).H) h,
      pairOneSrc (period := period) D *
        (codeBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
          (Sum.inr (RNatSort.comp 1))) k h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        (pairOneSrc (period := period) D)ᴴ =
      ComplexRecordData.leftLetter (codeBlock
        (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 1)) k h) :=
    fun k h => pairOneSrc_conj_pass (L := L) Y.M hV (RNatSort.comp 1) k h
  have hPF := openedNewCodes_pairFirst_pass Dt L 1 (RNatSort.comp 1)
  refine ComplexRecordData.right_of_slices (pairOneSrc (period := period) D) hU
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass (Sum.inr (RNatSort.comp 1)))
    (((openedNewCodes Dt L).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 1))
    r f g nf ng (middleAction (Dt (RNatSort.comp 1)).emb (fun x => c • Y.cellLegsAct Dt Y.jHostChartW hw 1 x))
    (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 1) pR *
      placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 1) pL)
    (carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
        (Sum.inl false)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
          false 1) g)ᴴ) pL *
      carriedFibre ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
        (Sum.inl true)) (fun g => (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S)
          true 1) g)ᴴ) pR)
    (cellWvPinBlock Y (cellPairPt S) (pL, pR)) hD hHD1 ?_ hconjS ?_
    (cellLegRChart Y Y.jHostChartW) (pairStateBlock Y (hostWireUnit Y)) (star (cSY))⁻¹ c
    (cellLegRChart_trace Y) (fun a => cellLegRChart_comm_pinBlock Y a (pL, pR))
    (cellRowE Y (Dt (RNatSort.comp 1)).emb (hw 1)) V h1 h2 ?_ WL _ (Y.hostDB : ℂ) hd0 (Complex.conj_natCast _)
    ?_ ?_ _ n T₀ hT mf mg hWL
  · -- the carried head block: the mate of the head block, read along the unitary
    rw [carriedHeads_eq_onLetterTwo C finite 1 pL pR, map_star_mul_herm hBL hBR]
    have e : onLetterTwo (A := Fin q) ((passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
        (openedNewCodes Dt L).W' 1).pass (Sum.inl true)) (copiedPt S true) pR *
        passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 1).pass
          (Sum.inl false)) (copiedPt S false) pL)ᵀ) =
        pairMate (placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) true 1) pR *
          placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) false 1) pL) := by
      rw [hsl1, hsl1, ← Matrix.mul_kronecker_mul, Matrix.one_mul, pairMate_kron_one]
    rw [e, pairMate_unitary_conj _ _ hmate, hHD1, mateLetter_eq_pairMate]
  · intro k h
    rw [kron_mapStar_eq_pairMate, pairMate_unitary_conj _ _ hmate, unitary_conj_adj]
    refine (congrArg (fun M => pairMate Mᴴ) (hconjS k h)).trans ?_
    rw [mateLetter_conjTranspose, kron_mapStar_eq_pairMate]
    rfl
  · intro k
    have hm := (congrArg (fun A => middleAction (Dt (RNatSort.comp 1)).emb A k) hact).trans
      (middleAction_conj2 (Dt (RNatSort.comp 1)).emb (fun x => c • cellPinAct Y (cellLegR Y Y.jHostChartW)
        (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hw 1)) x))
        (pairOneSrc (period := period) D)ᴴ (pairOneSrc (period := period) D) k)
    refine (congrArg (fun M => pairOneSrc (period := period) D * M * (pairOneSrc (period := period) D)ᴴ) hm).trans ?_
    exact (unitary_conj_back _ _ hUU).trans (middleAction_pinLegForm Y (Dt (RNatSort.comp 1)).emb (hw 1) c k)
  · intro h
    have e := openedPointAction_slice_passed Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 1 h
    have e2 := e.trans (sum_codeBlock_left_congr _ _ _ hPF.symm h)
    refine (congrArg (fun M => Matrix.trace (M * _)) e2.symm).trans ?_
    rw [← Matrix.mul_assoc]
    exact hjS h
  · intro h
    have e := openedPointAction_carried_cancel Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) 1 h
    have e2 := e.trans (sum_codeBlock_carried_congr _ _ _ hPF.symm h)
    refine (congrArg (fun M => Matrix.trace (_ * M)) e2.symm).trans ?_
    exact (mul_div_cancel₀ _ hd0).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
