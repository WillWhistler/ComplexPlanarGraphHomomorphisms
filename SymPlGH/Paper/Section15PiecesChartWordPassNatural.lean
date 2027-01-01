module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartDefs
public import SymPlGH.Paper.Section15ChartActionNatural
public import SymPlGH.Evaluation.Odd.Codes.FrobPointsRight

/-!
# Naturality of the chart action for a word of bundles

The two passages through the doubled wire and through the chart bundle
both compose by successive passage. Thus the one-letter naturality law
extends to all words, including the empty word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker
open SymPlGH.Even.Record (PassReaderNatural)

private theorem chartWord_cons_eq {L W Y : Type}
    [Fintype L] [DecidableEq L] [Fintype W] [DecidableEq W] [Fintype Y]
    (A : Matrix (Y × L) (L × Y) ℂ) (B : Matrix (Y × W) (W × Y) ℂ) :
    (A ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id *
      ((1 : Matrix L L ℂ) ⊗ₖ B).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) =
      successiveCablePassage A B := by
  ext ⟨y, l', w'⟩ ⟨⟨l, w⟩, y'⟩
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

private theorem chartWord_past_step {L W : Type} [Fintype L]
    (A : Matrix (L × L) (L × L) ℂ) (B : Matrix (L × W) (W × L) ℂ) :
    (Matrix.of fun (p : L × (L × W)) (r : (L × W) × L) =>
      ∑ m, A (p.1, p.2.1) (r.1.1, m) * B (m, p.2.2) (r.1.2, r.2)) =
      successiveCablePassage A B := rfl

private theorem chartWord_nil_natural {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (B : Z → Matrix Y Y ℂ) :
    PassReaderNatural (unitCarrierPassage (H := Y)) (unitCarrierPassage (H := Z)) B := by
  intro a c x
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
local notation "Z₀" => zeroAlgPairBundle M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "zw" => zeroWord M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Pw" => liftWordPassDW M xfer roots conj keep positive d hpc
set_option quotPrecheck false in
set_option hygiene false in
local notation "Xw" => wordPastZero M xfer roots conj keep positive d hpc

/-- The word passes the doubled wire by first passing its tail and then its head. -/
theorem chartWord_pass_succ (n : ℕ) :
    Pw (zw (n + 1)) = successiveCablePassage
      (bundlePassB M xfer roots conj keep positive d Z₀ [false, true]) (Pw (zw n)) :=
  chartWord_cons_eq (bundlePassB M xfer roots conj keep positive d Z₀ [false, true]) (Pw (zw n))

set_option maxHeartbeats 800000 in
/-- The passage through a chart bundle factors in the same order. -/
theorem chartWord_past_succ (n : ℕ) :
    Xw (n + 1) = successiveCablePassage
      (bundleCross M xfer roots conj keep positive d Z₀ Z₀) (Xw n) :=
  (wordPastZero.eq_2 M xfer roots conj keep positive d hpc n).trans
    (chartWord_past_step (bundleCross M xfer roots conj keep positive d Z₀ Z₀) (Xw n))

include lxfer in
/-- The action of a chart bundle is natural for passage of a word of chart bundles. -/
theorem chartWord_pass_natural (n : ℕ) :
    PassReaderNatural (Pw (zw n)) (Xw n) (chartSlices M xfer roots conj keep positive d hpc) := by
  induction n with
  | zero => exact chartWord_nil_natural (chartSlices M xfer roots conj keep positive d hpc)
  | succ n ih =>
    rw [chartWord_pass_succ, chartWord_past_succ]
    exact successiveCablePassage_readerNatural
      (chartAction_natural M xfer roots conj keep positive d hpc lxfer Z₀) ih

end SymPlGH.Paper.Section15Steps

