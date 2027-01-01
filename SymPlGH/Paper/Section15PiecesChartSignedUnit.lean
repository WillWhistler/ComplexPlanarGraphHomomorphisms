module

public import SymPlGH.Paper.Section15PiecesChartSignedProduct
public import SymPlGH.Paper.Section15PiecesLiftEmptyWord

/-!
# The unit of the grade-zero algebra as a map of the lifts

At the family of Lemma 15.67(a), the unit `u̲ = f̲ u_∅(𝟙)` of a bundle, for the lift `f̲` of a map of `𝔉₀` from the unit
object, read as a column from the empty word to the one-letter word, is passed by every bundle (Lemma 15.58); with
its realisability and the carrier law (`Section15PiecesLiftEmptyWord`) it is, beside the identity of `𝒩`, a map of the
lifts.

* `passedBy_singleCol`: a vector passed by `Z̲`, `R̲_{B,Z} (v ⊗ y) = y ⊗ v`, is passed by `Z̲` as a map of words;
* `unitCol_isWordLiftMap`: **the unit of a bundle beside the identity of `𝒩` is a map of the lifts**, up to a nonzero
  factor;
* `zeroUnitCol`, `zeroUnitCol_isWordLiftMap`, `zeroUnitCol_mem_cutLiftCalc`: **the unit of `𝔄̲`**, and cut by `e` a map
  of the calculus of the lifts at `e`, `[] → [𝔄]`.

Paper: Lemmas 15.57, 15.58, 15.67, 15.71 (the lift of `𝖠₀` with its unit).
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
local notation "LO" => LiftObj M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WL" => wordL M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wordAppend M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "U0" => unitBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

/-- **A vector passed by `Z̲` is passed by `Z̲` as a map of words** from the empty word: `R̲_{B,Z} (v ⊗ y) = y ⊗ v`
for every `y`. -/
theorem passedBy_singleCol (B : LO) (v : B.L → ℂ) (Z : LO)
    (hv : ∀ y : Z.L → ℂ, bundleCross M xfer roots conj keep positive d B Z *ᵥ (fun p => v p.1 * y p.2) =
      fun p => y p.1 * v p.2) :
    PassedBy M xfer roots conj keep positive d hpc (U := []) (U' := [B])
      (singleCol M xfer roots conj keep positive d hpc B v) Z := by
  unfold PassedBy
  ext ⟨z, x, ⟨⟩⟩ ⟨z', ⟨⟩⟩
  have e := congrFun (hv (Pi.single z' 1)) (z, x)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  have hA1 : ∀ p : WL ([B] ++ [Z]), WA [B] [Z] p = ((p.1, ()), p.2) := fun _ => rfl
  have hA2 : ∀ p : WL ([] ++ [Z]), WA [] [Z] p = ((), p) := fun _ => rfl
  have hA3 : ∀ p : WL ([Z] ++ [B]), WA [Z] [B] p = ((p.1, ()), p.2) := fun _ => rfl
  have hA4 : ∀ p : WL ([Z] ++ []), WA [Z] [] p = ((p.1, ()), ()) := fun _ => rfl
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∀ F : WL ([B] ++ [Z]) → ℂ, ∑ w, F w = ∑ x₁ : B.L, ∑ z₁ : Z.L, F (x₁, z₁, ()) := fun F => by
    change ∑ w : B.L × (Z.L × Unit), F w = _
    simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [hL]
  erw [Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hA1, hA2, hA3, hA4, singleCol,
    Matrix.of_apply]
  have hX : ∀ (x₁ : B.L) (z₁ : Z.L), wordCross M xfer roots conj keep positive d hpc [B] [Z] ((z, ()), (x, ()))
      ((x₁, ()), (z₁, ())) = bundleCross M xfer roots conj keep positive d B Z (z, x) (x₁, z₁) :=
    fun x₁ z₁ => wordCross_single_apply M xfer roots conj keep positive d hpc B Z z x x₁ z₁
  have hu : ∀ u v : WL [], (u = v) = True := fun _ _ => eq_true rfl
  simp only [hX, Prod.mk.injEq, hu, and_true, ite_true, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  refine Eq.trans ?_ (Eq.trans e ?_)
  · refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single z']
    · exact if_pos rfl
    · intro y _ hne
      exact if_neg fun h => hne (congrArg Prod.fst h)
    · simp
  · rw [Finset.sum_eq_single z]
    · erw [Fintype.sum_eq_single PUnit.unit (fun u h => absurd (Subsingleton.elim u _) h)]
      rw [if_pos rfl]
      erw [wordCross_nil_apply]
      by_cases hz : z = z' <;> simp [hz]
    · intro y _ hne
      exact Fintype.sum_eq_zero _ fun u => if_neg fun h => hne h.symm
    · simp

include lxfer in
/-- **The unit of a bundle beside the identity of `𝒩` is a map of the lifts**, up to a nonzero factor (Lemmas 15.57,
15.58, 15.67). -/
theorem unitCol_isWordLiftMap (B : LO) {u : Matrix B.X.Xo (U0).X.Xo ℂ} (hu : F0Map (U0).X B.X u)
    (fl : Matrix B.L (U0).L ℂ) (hfl : IsLiftOf (U0).base B.base u fl)
    {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords} {k : ℕ}
    (R : Cs.FrameResolution k) : ∃ a : ℂ, a ≠ 0 ∧
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
      (a • singleCol M xfer roots conj keep positive d hpc B (bundleUnitVecL M xfer roots conj keep positive d hpc B fl))) := by
  obtain ⟨a, ha, hW⟩ := wordWC_nil_realisable_bundleUnitVecL M xfer roots conj keep positive d lxfer hpc B hu fl hfl
  refine ⟨a, ha, isWordLiftMap_one_kron M xfer roots conj keep positive d lxfer hpc hper R _ hW ?_ fun Z => ?_⟩
  · intro s x y
    rw [Matrix.mul_smul, Matrix.smul_mul,
      carrierHom_nil_bundleUnitVecL M xfer roots conj keep positive d lxfer hpc B hu fl hfl s x y]
  · exact passedBy_smul M xfer roots conj keep positive d hpc a Z
      (passedBy_singleCol M xfer roots conj keep positive d hpc B _ Z
        (bundleUnit_passes M xfer roots conj keep positive d hpc lxfer B Z hu fl hfl).2.2)

/-- **The unit of the grade-zero algebra `𝔄` on the words**, the column of `u̲ = f̲ u_∅(𝟙)`, `[] → [𝔄]`. -/
abbrev zeroUnitCol : Matrix (WL [BA]) (WL []) ℂ :=
  singleCol M xfer roots conj keep positive d hpc (BA)
    (bundleUnitVecL M xfer roots conj keep positive d hpc (BA) (zeroAlgFl M xfer roots conj keep positive d hpc))

/-- **The unit of `𝔄̲` beside the identity of `𝒩` is a map of the lifts**, up to a nonzero factor. -/
theorem zeroUnitCol_isWordLiftMap {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
    {k : ℕ} (R : Cs.FrameResolution k) : ∃ a : ℂ, a ≠ 0 ∧
    IsWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (a • zeroUnitCol M xfer roots conj keep positive d hpc)) := by
  obtain ⟨c, hc0, hc⟩ := zeroAlgBundle_unit_F0 M xfer roots conj keep positive d hpc
  obtain ⟨a, ha, h⟩ := unitCol_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper (BA) hc
    (c • zeroAlgFl M xfer roots conj keep positive d hpc) ((zeroAlgFl_spec M xfer roots conj keep positive d hpc).smul' M c) R
  refine ⟨a * c, mul_ne_zero ha hc0, ?_⟩
  have e : a • singleCol M xfer roots conj keep positive d hpc (BA)
      (bundleUnitVecL M xfer roots conj keep positive d hpc (BA) (c • zeroAlgFl M xfer roots conj keep positive d hpc)) =
      (a * c) • zeroUnitCol M xfer roots conj keep positive d hpc := by
    ext p r
    simp only [singleCol, bundleUnitVecL, Matrix.smul_apply, Matrix.of_apply, Matrix.smul_mul, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul]
    ring
  rwa [e] at h

/-- **The unit of `𝔄̲`, cut by `e`, is a map of the calculus of the lifts at `e`**: `(L_e ⊗ 1)(1_𝒩 ⊗ u̲) : [] → [𝔄]`. -/
theorem zeroUnitCol_mem_cutLiftCalc {Cs : (jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Coords}
    {k : ℕ} (R : Cs.FrameResolution k) (e : Fin k → ℂ) :
    wordLeft M xfer roots conj keep positive d lxfer hpc R [BA] e *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ zeroUnitCol M xfer roots conj keep positive d hpc) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] [BA] := by
  obtain ⟨b, hb0, hb⟩ := zeroUnitCol_isWordLiftMap M xfer roots conj keep positive d lxfer hpc hper R
  have hmem : wordLeft M xfer roots conj keep positive d lxfer hpc R [BA] e *
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (b • zeroUnitCol M xfer roots conj keep positive d hpc)) ∈
      (cutLiftCalc M xfer roots conj keep positive d lxfer hpc hper R e).maps [] [BA] :=
    Submodule.subset_span ⟨_, hb, rfl⟩
  have h := Submodule.smul_mem _ b⁻¹ hmem
  rwa [Matrix.kronecker_smul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb0, one_smul] at h

end SymPlGH.Paper.Section15Steps
