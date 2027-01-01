module

public import SymPlGH.Paper.Section15PiecesChartSummandDimSep
public import SymPlGH.Paper.Section15PiecesChartSignedUnit
public import SymPlGH.Paper.Section15PiecesCentreSeparability
public import SymPlGH.Paper.Section15PiecesLiftCross

/-!
# The separability diagram of `𝔄̲` on the words (Lemma 15.72, Step 8)

The separability diagram of bundles of words `sepWord` of the product `m̲` of `𝔄̲` on the words, its unit and the
passage of `[𝔄]` through itself is the separability diagram of the bundled code (`sepDiagramMat` of `m̲`, the passage
`c̲` of the bundle through itself and the cup `m̲^* u̲`) beside the identity of the empty word.

* `zeroMulWord_eq_beside`, `zeroUnitCol_eq_beside`, `pairCrossW_zeroAlg`, `zeroCup_eq_beside`, `sepCupW_zeroAlg`: the
  pieces on the words;
* `sepWord_zeroAlg`: **`sepWord m̲ u̲ = sepDiagramMat m̲ c̲ (m̲^* u̲) ⊗ 1`**.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*); Lemma 15.63 (Step 3, *The centre*).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

/-! ### Maps beside the identity of the empty word -/

section Beside

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- The reassociation `H ⊗ (H ⊗ (H ⊗ Y)) ≃ (H ⊗ (H ⊗ H)) ⊗ Y`. -/
def assoc3 (H Y : Type) : H × (H × (H × Y)) ≃ (H × (H × H)) × Y :=
  (Equiv.prodCongr (Equiv.refl H) (Equiv.prodAssoc H H Y).symm).trans (Equiv.prodAssoc H (H × H) Y).symm

/-- `1 ⊗ (N ⊗ 1)` read as `(1 ⊗ N) ⊗ 1`. -/
theorem one_kron_beside (N : Matrix H (H × H) ℂ) :
    (1 : Matrix H H ℂ) ⊗ₖ ((N ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id (Equiv.prodAssoc H H Y).symm) =
      (((1 : Matrix H H ℂ) ⊗ₖ N) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc H H Y).symm (assoc3 H Y) := by
  ext ⟨a, b, y⟩ ⟨a', b', c', y'⟩
  simp [assoc3, Matrix.kroneckerMap_apply, mul_assoc]

/-- Products of maps beside the identity, through matching reindexings. -/
theorem beside_mul_beside {A B C A' B' C' : Type} [Fintype B] [DecidableEq B] [Fintype B']
    (f : Matrix A B ℂ) (g : Matrix B C ℂ) (e₁ : A' → A × Y) (e₂ : B' ≃ B × Y) (e₃ : C' → C × Y) :
    (f ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix e₁ e₂ * (g ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix e₂ e₃ =
      ((f * g) ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix e₁ e₃ := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end Beside

set_option quotPrecheck false in
set_option hygiene false in
local notation "H" => (BA).L

set_option quotPrecheck false in
set_option hygiene false in
local notation "mB" => (zeroAlgCode M xfer roots conj keep positive d hpc).m

set_option quotPrecheck false in
set_option hygiene false in
local notation "uB" => (zeroAlgCode M xfer roots conj keep positive d hpc).η

set_option quotPrecheck false in
set_option hygiene false in
local notation "cB" => bundleCross M xfer roots conj keep positive d (BA) (BA)

/-- The product of `𝔄̲` on the words is the bundled product beside the empty word. -/
theorem zeroMulWord_eq_beside :
    zeroMulWord M xfer roots conj keep positive d hpc =
      (mB ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix id (Equiv.prodAssoc H H (WL [])).symm := rfl

/-- The unit of `𝔄̲` on the words is the bundled unit beside the empty word. -/
theorem zeroUnitCol_eq_beside :
    zeroUnitCol M xfer roots conj keep positive d hpc =
      (uB ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix id (fun y => ((), y)) := by
  ext ⟨x, ⟨⟩⟩ ⟨⟩
  simp [zeroUnitCol, singleCol, bundleUnitVecL, bundleUnitVec, Matrix.kroneckerMap_apply]

/-- The passage of `[𝔄]` through itself is the passage of the bundle beside the empty word. -/
theorem pairCrossW_zeroAlg :
    pairCrossW M xfer roots conj keep positive d hpc [BA] [BA] =
      (cB ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix (Equiv.prodAssoc H H (WL [])).symm
        (Equiv.prodAssoc H H (WL [])).symm :=
  wordCross_single_eq M xfer roots conj keep positive d hpc (BA) (BA)

/-- The cup `m̲^* u̲` on the words is the bundled cup beside the empty word. -/
theorem zeroCup_eq_beside :
    (zeroMulWord M xfer roots conj keep positive d hpc)ᴴ * zeroUnitCol M xfer roots conj keep positive d hpc =
      ((mBᴴ * uB) ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix (Equiv.prodAssoc H H (WL [])).symm
        (fun y => ((), y)) := by
  rw [zeroMulWord_eq_beside, zeroUnitCol_eq_beside, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
  exact beside_mul_beside _ _ _ (Equiv.refl _) _

theorem wordAppend_pair_single (B : LiftObj M xfer roots conj keep positive d hpc) (a b c : B.L) :
    wordAppend M xfer roots conj keep positive d hpc [B, B] [B] (a, b, c, ()) = ((a, b, ()), (c, ())) := rfl

theorem wordAppend_nil_single (B : LiftObj M xfer roots conj keep positive d hpc) (x : B.L) :
    wordAppend M xfer roots conj keep positive d hpc [] [B] (x, ()) = ((), (x, ())) := rfl

/-- **The cup strand of `𝔄̲` on the words** is `α (m̲^* u̲ ⊗ 1) λ⁻¹` beside the empty word. -/
theorem sepCupW_zeroAlg :
    sepCupW M xfer roots conj keep positive d hpc (BA) (zeroMulWord M xfer roots conj keep positive d hpc)
        (zeroUnitCol M xfer roots conj keep positive d hpc) =
      ((Coord.permMatrix (Equiv.prodAssoc H H H) * ((mBᴴ * uB) ⊗ₖ (1 : Matrix H H ℂ)) *
          Coord.permMatrix (Equiv.punitProd H).symm) ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ)).submatrix
        (assoc3 H (WL [])) id := by
  unfold sepCupW
  rw [zeroCup_eq_beside, Coord.mul_permMatrix, Coord.permMatrix_mul]
  ext ⟨a, b, c, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, id, List.singleton_append]
  rw [wordAppend_pair_single, wordAppend_nil_single]
  simp only [assoc3, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
    Equiv.prodAssoc_symm_apply, Matrix.one_apply]
  by_cases h : c = x
  · subst h; simp
  · have h' : ¬ ((c, ()) : (BA).L × Unit) = (x, ()) := fun e => h (congrArg Prod.fst e)
    simp [h, h']

/-- **The separability diagram of `𝔄̲` on the words is that of the bundled code beside the empty word.** -/
theorem sepWord_zeroAlg :
    sepWord M xfer roots conj keep positive d hpc (BA) (zeroMulWord M xfer roots conj keep positive d hpc)
        (zeroUnitCol M xfer roots conj keep positive d hpc) =
      sepDiagramMat mB cB (mBᴴ * uB) ⊗ₖ (1 : Matrix (WL []) (WL []) ℂ) := by
  unfold sepWord
  rw [sepCupW_zeroAlg, pairCrossW_zeroAlg, zeroMulWord_eq_beside]
  rw [beside_mul_beside _ _ _ (Equiv.prodAssoc H H (WL [])).symm _]
  unfold pairOneKron
  rw [one_kron_beside, beside_mul_beside _ _ _ (Equiv.prodAssoc H H (WL [])).symm _,
    beside_mul_beside _ _ _ (assoc3 H (WL [])) _]
  unfold sepDiagramMat
  simp only [Matrix.mul_assoc, Matrix.submatrix_id_id]

end SymPlGH.Paper.Section15Steps
