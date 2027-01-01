module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15PiecesT2_1572CalcProd
public import SymPlGH.Paper.Section15PiecesPassages1572

/-!
# Passing a word of bundles through a piece

The passage of a word through the doubled wire and the inverse passage
of the piece code through the word both compose by successive passage.
Thus the naturality of the piece action extends to words, and the
passage on the numbered lift intertwines the two piece projections.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem chart_piece_cable_cons {Y L W : Type} [Fintype Y] [Fintype L] [DecidableEq L]
    [Fintype W] [DecidableEq W] (A : Matrix (Y × L) (L × Y) ℂ) (B : Matrix (Y × W) (W × Y) ℂ) :
    (A ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc Y L W).symm id *
      ((1 : Matrix L L ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc L Y W) (Equiv.prodAssoc L W Y) =
      successiveCablePassage A B := by
  rw [successiveCablePassage_eq_placements]
  exact (Matrix.submatrix_mul_equiv (A ⊗ₖ (1 : Matrix W W ℂ))
    (((1 : Matrix L L ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc L Y W) (Equiv.prodAssoc L W Y))
    (Equiv.prodAssoc Y L W).symm (Equiv.prodAssoc L Y W).symm id).symm

private theorem chart_piece_cable_nil {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (P : Matrix (Unit × Z) (Z × Unit) ℂ)
    (hP : ∀ a b, passageBlock P a b = if a = b then 1 else 0)
    (B : Z → Matrix Y Y ℂ) :
    PassReaderNatural (unitCarrierPassage (H := Y)) Pᴴ B := by
  have h : Pᴴ = unitCarrierPassage (H := Z) := by
    ext ⟨z, ⟨⟩⟩ ⟨⟨⟩, z'⟩
    change star ((passageBlock P z' z) () ()) = (1 : Matrix Z Z ℂ) z z'
    rw [hP]
    by_cases e : z = z'
    · subst z'; simp
    · simp [e, Ne.symm e]
  rw [h]
  intro a b x
  simp [passageBlock_unitCarrierPassage, Matrix.one_apply]

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "bc" => bundleJointCarrier lxfer (partCFamily M xfer roots conj keep positive d hpc)
set_option quotPrecheck false in
set_option hygiene false in
local notation "wc" => liftWordCarrier M xfer roots conj keep positive d lxfer hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pw" => liftWordPassDW M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Act" => pieceAction M xfer roots conj keep positive d lxfer hpc

/-- Naturality of the piece action for the inverse passage of its code through a word. -/
theorem chart_piece_word_natural : ∀ U : List (LiftObj M xfer roots conj keep positive d hpc),
    PassReaderNatural (Pw U) ((wc U).pass pieceSort)ᴴ (placeSlice Act)
  | [] => chart_piece_cable_nil ((wc []).pass pieceSort)
      (liftWordCarrier_nil_block M xfer roots conj keep positive d lxfer hpc pieceSort) (placeSlice Act)
  | B :: U => by
    have hl : ((bc B).pass pieceSort)ᴴ =
        bundleCross M xfer roots conj keep positive d B (pairLoopsBundle M xfer roots conj keep positive d hpc true) := by
      show (bundleCross M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc true) B)ᴴ = _
      rw [Corner.bundleCross_eq_conjTranspose M xfer roots conj keep positive d _ _ lxfer,
        Matrix.conjTranspose_conjTranspose]
    have h := pieceAction_natural M xfer roots conj keep positive d lxfer hpc B
    rw [← hl] at h
    rw [liftWordPassDW, liftWordCarrier, FrobCodeFamily.Carrier.tensor_pass,
      successiveCarrierPassage_adjoint, chart_piece_cable_cons]
    exact successiveCablePassage_readerNatural h (chart_piece_word_natural U)

variable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "G₀" => pieceProj M xfer roots conj keep positive d lxfer hpc R

/-- The passage of a numbered word intertwines the projections of a piece. -/
theorem chart_piece_pass_word (U : List (LiftObj M xfer roots conj keep positive d hpc)) (x : Cs.X pieceSort) :
    liftStrandPass (Pw U) * afterCarrier (R.carrierPass (wc U)) (G₀ x) =
      (G₀ x ⊗ₖ (1 : Matrix (WL U) (WL U) ℂ)) * liftStrandPass (Pw U) :=
  liftStrandPass_mul_afterCarrier_openedProj R (wc U) pieceSort Act (Pw U)
    (chart_piece_word_natural M xfer roots conj keep positive d lxfer hpc U) x

/-- Intertwining for the word of chart bundles acting on a string. -/
theorem chart_piece_pass (n : ℕ) (x : Cs.X pieceSort) :
    liftStrandPass (Pw (zw n)) * afterCarrier (R.carrierPass (wc (zw n))) (G₀ x) =
      (G₀ x ⊗ₖ (1 : Matrix (WL (zw n)) (WL (zw n)) ℂ)) * liftStrandPass (Pw (zw n)) :=
  chart_piece_pass_word M xfer roots conj keep positive d lxfer hpc R (zw n) x

end SymPlGH.Paper.Section15Steps
