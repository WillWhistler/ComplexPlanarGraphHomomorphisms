module

public import SymPlGH.Paper.Section15Lemma1572BundlePairActions
public import SymPlGH.Paper.Section15EqualLabelsPrintedUnit
public import SymPlGH.Paper.Section15StepsBundlesCoarseCable
public import SymPlGH.Paper.Section15StepsBundlesBraidSymmetry
public import SymPlGH.Paper.Section15StepsBundlesCoarseFree
public import SymPlGH.Evaluation.Odd.Record.RelPassLetters
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairCarriedOn

/-!
# Lemma 15.72(iii): the passages of the image of the pair of a bundle through the codes

At the bundles with products and units of Lemma 15.67, opened through the normalized realisation embedding, with the
relative units `a = f̲ u_∅` (`bundleRel`):

* `bundleCell_carrier`: the codes pass the opened coordinates of a bundle, its pair beside its cell word, as they
  pass the pair beside the string of the bundle;
* `bundleRel_relMixOpened`: **an old code passing a bundle passes, in the opened coordinates, the pair and then the
  cell word** (`RelMixOpened`), the realisation being a map of carriers (Lemma 15.57);
* `bundleRel_relCross`: **the image of the pair passing a bundle is the pair passing its opened word** (`RelCross`),
  `a` carrying the passage of the coarse numbers through a bundle to the passage of the bundle (Lemma 15.58(vi));
* `bundleRel_relCrossBack`: **the image of the pair passing back** (`RelCrossBack`), by the inverse passages;
* `bundleRel_pairRightCarriedOn`: the functions of the pairs act from the right through the presentation
  (`PairRightCarriedOn`).

Paper: Lemma 15.72(iii) (the realisable central projections); Lemmas 15.57, 15.58, 15.67; Lemmas 13.19, 15.17.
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

open Matrix SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Record
open SymPlGH.CopyPartition (reindexCarrierPassage)
open SymPlGH.Paper.Section15 (tupCarrier tupCarrier_pass)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Matrices on product vectors and reindexed identities -/

section Generic

variable {R A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

variable {A' : Type} [Fintype A'] [DecidableEq A'] (e : A ≃ A') {H I : Type} [Fintype H] [DecidableEq H]

/-- The identity on new coordinates beside a matrix. -/
theorem kron_one_reindexEquiv (X : Matrix I H ℂ) :
    X ⊗ₖ (1 : Matrix A' A' ℂ) =
      (X ⊗ₖ (1 : Matrix A A ℂ)).submatrix ((Equiv.refl I).prodCongr e.symm) ((Equiv.refl H).prodCongr e.symm) := by
  ext ⟨i, a⟩ ⟨h, a'⟩
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, kroneckerMap_apply,
    Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

theorem one_kron_reindexEquiv (X : Matrix I H ℂ) :
    (1 : Matrix A' A' ℂ) ⊗ₖ X =
      ((1 : Matrix A A ℂ) ⊗ₖ X).submatrix (e.symm.prodCongr (Equiv.refl I)) (e.symm.prodCongr (Equiv.refl H)) := by
  ext ⟨a, i⟩ ⟨a', h⟩
  simp only [submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, kroneckerMap_apply,
    Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

end Generic

section Bundles

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Fine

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- The carrier of the pair and of the string of a bundle. -/
abbrev bundleAmbCarrier (t : ι) :
    (shoreFamily M).Carrier ((shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d W t)) :=
  (tupCarrier (shoreFamily M) bundleSort).tensor
    ((shoreKindCharts M).strCarrier (bundleLegs M xfer roots conj keep positive d W t))

/-- The normalized realisation embedding, on the labels of the bundle. -/
abbrev bundleEmbL (t : ι) :
    Matrix ((shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d W t)) (W t).B.L ℂ :=
  (((Real.sqrt (placeScale pair (W t).B.X.word) : ℝ) : ℂ)⁻¹) •
    bundleReal M xfer roots conj keep positive d hpc (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii

/-- The relative unit `a = f̲ u_∅` of a bundle, on the tuples. -/
abbrev bundleUnitL (t : ι) : Matrix (W t).B.L ((shoreFamily M).Tup bundleSort) ℂ :=
  (W t).fl * unitBundleLift M xfer roots conj keep positive d hpc

/-- The coordinates of the pair and the string of a bundle. -/
abbrev BundleAmb (t : ι) : Type :=
  (shoreFamily M).Tup bundleSort × strType q (bundleLegs M xfer roots conj keep positive d W t)

/-- The codes pass the two slots of a pair as they pass the tuples. -/
theorem pairCarrier_eq_tup :
    pairCarrier (shoreFamily M) = (tupCarrier (shoreFamily M) bundleSort).ofEquiv (pairTupEquiv' (shoreFamily M)).symm := by
  refine CodeFamily.Carrier.ext_pass (funext fun s => ?_)
  rw [pairCarrier_pass, CodeFamily.Carrier.ofEquiv_pass, reindexCarrierPassage, tupCarrier_pass, codePassPair,
    show successiveCablePassage ((shoreFamily M).cross false s) ((shoreFamily M).cross true s) =
      slotPairPass ((shoreFamily M).lineCarrier s) from rfl,
    slotPairPass_eq_framePassage, conjTranspose_submatrix]

/-- **The codes pass the opened coordinates of a bundle as they pass its pair beside its string.** -/
theorem bundleCell_carrier (t : ι) :
    (pairCarrier (shoreFamily M)).tensor
        (Fine.wordCar (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W t)) =
      (bundleAmbCarrier M xfer roots conj keep positive d W t).ofEquiv
        (bundleCellEquiv M xfer roots conj keep positive d W t).symm := by
  rw [pairCarrier_eq_tup, wordCar_legWord, Carrier.ofEquiv_tensor]
  rfl

/-- The opened coordinates followed by the coordinates of the bundle are the identity. -/
theorem bundleCellEquiv_comp (t : ι) :
    (⇑((pairTupEquiv' (shoreFamily M)).symm.prodCongr (legWordEquiv q (bundleLegs M xfer roots conj keep positive d W t))) ∘
      ⇑(bundleCellEquiv M xfer roots conj keep positive d W t)) = id := by
  funext ⟨x, s⟩
  simp only [Function.comp_apply, bundleCellEquiv, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_apply_apply, id]
  exact Prod.ext rfl ((legWordEquiv q _).apply_symm_apply s)

/-- **The passage of an old code through the opened coordinates of a bundle** is its passage through the pair beside
the string. -/
theorem codePassOpened_bundle (t : ι) (s : Bool) :
    (codePassOpened (shoreFamily M) (bundleLetterCarrier M) s (bundleCellWord M xfer roots conj keep positive d W t)).submatrix
        (Prod.map (bundleCellEquiv M xfer roots conj keep positive d W t) id)
        (Prod.map id (bundleCellEquiv M xfer roots conj keep positive d W t)) =
      (bundleAmbCarrier M xfer roots conj keep positive d W t).pass s := by
  have h := congrArg (fun X => X.pass s) (bundleCell_carrier M xfer roots conj keep positive d W t)
  rw [codePassOpened, ← pairCarrier_pass, ← CodeFamily.Carrier.tensor_pass, h, CodeFamily.Carrier.ofEquiv_pass,
    reindexCarrierPassage, submatrix_submatrix]
  ext ⟨⟨x, w⟩, c⟩ ⟨c', ⟨x', w'⟩⟩
  simp only [submatrix_apply, Function.comp_apply, Prod.map_apply, Equiv.prodCongr_apply, Equiv.refl_apply, id,
    Equiv.symm_apply_apply]

/-- **An old code passing a bundle passes, in the opened coordinates, the pair and then the cell word**
(`RelMixOpened`). -/
theorem bundleRel_relMixOpened :
    RelMixOpened (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) (bundleLetterCarrier M)
      (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
      (bundleCellEquiv M xfer roots conj keep positive d W) := by
  intro s t
  have hh := (matrixCarrierNaturality_iff_block _ _ _).mpr
    (liftReal_hom M xfer roots conj keep positive d bundleSort hpc (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii s)
  rw [codePassOpened_bundle]
  unfold bundleEmb
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg _ hh.symm

include lxfer in
/-- **The image of the pair passing a bundle, unembedded**: `R̲_{X,Z} (a ⊗ 1) = (1 ⊗ a) τ_Z`. -/
theorem bundleCross_unitMap (t t' : ι) :
    bundleCross M xfer roots conj keep positive d (W t).B (W t').B *
        (bundleUnitL M xfer roots conj keep positive d W t ⊗ₖ (1 : Matrix (W t').B.L (W t').B.L ℂ)) =
      ((1 : Matrix (W t').B.L (W t').B.L ℂ) ⊗ₖ bundleUnitL M xfer roots conj keep positive d W t) *
        bundleTauPair M xfer roots conj keep positive d (W t').B := by
  refine matrix_ext_prodVec fun α y => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kron_mulVec_prod, Matrix.one_mulVec]
  exact bundleUnitMap_cross M xfer roots conj keep positive d hpc lxfer (W t).B (W t').B (W t).hu (W t).fl (W t).hfl
    α y

/-- The passage of the coarse numbers through a bundle is the cable of the passages of the codes through it. -/
theorem bundleTauPair_eq (t : ι) :
    bundleTauPair M xfer roots conj keep positive d (W t).B =
      (shoreFamily M).framePassage (bundleCodeCarrier M xfer roots conj keep positive d (W t).B) bundleSort :=
  longTau_eq_framePassage M xfer roots conj keep positive d bundleSort hpc (W t).B.X (W t).B.i (W t).B.hi
    (W t).B.hii (Pt := 1) bundleSort

/-- The realisation of a bundle carries the passage of the coarse numbers through the bundle to their passage through
its pair and its string. -/
theorem bundleEmb_tauPair (t : ι) :
    (bundleEmbL M xfer roots conj keep positive d W t ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) *
        bundleTauPair M xfer roots conj keep positive d (W t).B =
      (shoreFamily M).framePassage (bundleAmbCarrier M xfer roots conj keep positive d W t) bundleSort *
        ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ
          bundleEmbL M xfer roots conj keep positive d W t) := by
  have hN := framePassage_natural_of_hom
    (liftReal_hom M xfer roots conj keep positive d bundleSort hpc (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii)
    bundleSort
  rw [bundleTauPair_eq, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul, Matrix.mul_smul]
  exact congrArg _ hN

/-- **The pair passing the pair is self-adjoint**: the tuples pass the tuples symmetrically. -/
theorem pairPassPair_shore_adj : (pairPassPair (shoreFamily M))ᴴ = pairPassPair (shoreFamily M) := by
  set e := pairTupEquiv' (shoreFamily M)
  have h1 : pairPassPair (shoreFamily M) =
      ((shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) bundleSort).submatrix
        (Prod.map e.symm e.symm) (Prod.map e.symm e.symm) := by
    rw [← slotPairPass_pairCarrier, slotPairPass_eq_framePassage, pairCarrier_eq_tup, framePassage_ofEquiv,
      submatrix_submatrix]
    rfl
  have hs := framePassage_tupCarrier_symm (F := shoreFamily M) bundleSort bundleSort
  rw [h1, conjTranspose_submatrix, ← hs]

/-- **The opened passage of a pair through the opened word of a bundle** is the passage of the tuples through its pair
and its string. -/
theorem openedPassPair_bundle (t : ι) :
    ((openedPassPair (shoreFamily M) (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W t)).submatrix
        (Prod.map id (bundleCellEquiv M xfer roots conj keep positive d W t))
        (Prod.map (bundleCellEquiv M xfer roots conj keep positive d W t) id))ᴴ =
      ((shoreFamily M).framePassage (bundleAmbCarrier M xfer roots conj keep positive d W t) bundleSort).submatrix
        ((Equiv.refl _).prodCongr (pairTupEquiv' (shoreFamily M)).symm)
        ((pairTupEquiv' (shoreFamily M)).symm.prodCongr (Equiv.refl _)) := by
  have hO : (openedPassPair (shoreFamily M) (bundleLetterCarrier M)
      (bundleCellWord M xfer roots conj keep positive d W t))ᴴ =
      slotPairPass ((pairCarrier (shoreFamily M)).tensor
        (Fine.wordCar (bundleLetterCarrier M) (bundleCellWord M xfer roots conj keep positive d W t))) := by
    rw [openedPassPair, slotPairPass_tensor, slotPairPass_pairCarrier, successiveCarrierPassage,
      pairPassPair_shore_adj]
  rw [conjTranspose_submatrix, hO, bundleCell_carrier, slotPairPass_eq_framePassage, framePassage_ofEquiv,
    submatrix_submatrix, submatrix_submatrix]
  ext ⟨i, p⟩ ⟨p', i'⟩
  simp only [submatrix_apply, Function.comp_apply, Prod.map_apply, Equiv.prodCongr_apply, Equiv.refl_apply, id,
    Equiv.symm_apply_apply, Equiv.prodCongr_symm, Equiv.symm_symm]

/-- The relative unit of a bundle beside the identity, read on the tuples. -/
theorem bundleRel_kron_one (t : ι) {H : Type} [Fintype H] [DecidableEq H] :
    ((bundleUnitL M xfer roots conj keep positive d W t).submatrix id (pairTupEquiv' (shoreFamily M)).symm) ⊗ₖ
        (1 : Matrix H H ℂ) =
      (bundleUnitL M xfer roots conj keep positive d W t ⊗ₖ (1 : Matrix H H ℂ)).submatrix id
        ((pairTupEquiv' (shoreFamily M)).symm.prodCongr (Equiv.refl H)) := by
  ext ⟨h, x⟩ ⟨p, x'⟩
  rfl

theorem one_kron_bundleRel (t : ι) {H : Type} [Fintype H] [DecidableEq H] :
    (1 : Matrix H H ℂ) ⊗ₖ
        ((bundleUnitL M xfer roots conj keep positive d W t).submatrix id (pairTupEquiv' (shoreFamily M)).symm) =
      ((1 : Matrix H H ℂ) ⊗ₖ bundleUnitL M xfer roots conj keep positive d W t).submatrix id
        ((Equiv.refl H).prodCongr (pairTupEquiv' (shoreFamily M)).symm) := by
  ext ⟨x, h⟩ ⟨x', p⟩
  rfl

/-- An intertwining relation between unitaries, inverted: from `P A = B S` with `P^* P = 1` and `S S^* = 1`,
`P^* B = A S^*`. -/
theorem adj_of_intertwine {X₁ X₂ X₃ X₄ : Type} [Fintype X₁] [Fintype X₂] [Fintype X₃] [Fintype X₄] [DecidableEq X₂]
    [DecidableEq X₄] (P : Matrix X₁ X₂ ℂ) (A : Matrix X₂ X₃ ℂ) (B : Matrix X₁ X₄ ℂ) (S : Matrix X₄ X₃ ℂ)
    (h : P * A = B * S) (hP : Pᴴ * P = 1) (hS : S * Sᴴ = 1) : Pᴴ * B = A * Sᴴ := by
  calc Pᴴ * B = Pᴴ * B * (S * Sᴴ) := by rw [hS, Matrix.mul_one]
    _ = Pᴴ * (B * S) * Sᴴ := by simp only [Matrix.mul_assoc]
    _ = Pᴴ * P * A * Sᴴ := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = A * Sᴴ := by rw [hP, Matrix.one_mul]

/-- Two maps on the two factors commute. -/
theorem kron_comm_mul {A A' B B' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] [Fintype B'] [DecidableEq B'] (X : Matrix A' A ℂ) (Y : Matrix B' B ℂ) :
    (X ⊗ₖ (1 : Matrix B' B' ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ Y) = ((1 : Matrix A' A' ℂ) ⊗ₖ Y) * (X ⊗ₖ (1 : Matrix B B ℂ)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

theorem kron_comm_mul' {A A' B B' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] [Fintype B'] [DecidableEq B'] (X : Matrix A' A ℂ) (Y : Matrix B' B ℂ) :
    ((1 : Matrix A' A' ℂ) ⊗ₖ Y) * (X ⊗ₖ (1 : Matrix B B ℂ)) = (X ⊗ₖ (1 : Matrix B' B' ℂ)) * ((1 : Matrix A A ℂ) ⊗ₖ Y) :=
  (kron_comm_mul X Y).symm

include lxfer in
/-- **`RelCross` on the labels of the bundles.** -/
theorem bundleRel_relCrossL (t' t : ι) :
    (bundleEmbL M xfer roots conj keep positive d W t' ⊗ₖ (1 : Matrix (W t).B.L (W t).B.L ℂ)) *
        bundleCross M xfer roots conj keep positive d (W t).B (W t').B *
        ((bundleUnitL M xfer roots conj keep positive d W t).submatrix id (pairTupEquiv' (shoreFamily M)).symm ⊗ₖ
          (1 : Matrix (W t').B.L (W t').B.L ℂ)) =
      ((1 : Matrix (BundleAmb M xfer roots conj keep positive d W t') (BundleAmb M xfer roots conj keep positive d W t') ℂ)
          ⊗ₖ (bundleUnitL M xfer roots conj keep positive d W t).submatrix id (pairTupEquiv' (shoreFamily M)).symm) *
        ((openedPassPair (shoreFamily M) (bundleLetterCarrier M)
            (bundleCellWord M xfer roots conj keep positive d W t')).submatrix
          (Prod.map id (bundleCellEquiv M xfer roots conj keep positive d W t'))
          (Prod.map (bundleCellEquiv M xfer roots conj keep positive d W t') id))ᴴ *
        ((1 : Matrix ((shoreFamily M).X false × (shoreFamily M).X true)
          ((shoreFamily M).X false × (shoreFamily M).X true) ℂ) ⊗ₖ bundleEmbL M xfer roots conj keep positive d W t') := by
  have hL : (bundleEmbL M xfer roots conj keep positive d W t' ⊗ₖ (1 : Matrix (W t).B.L (W t).B.L ℂ)) *
      bundleCross M xfer roots conj keep positive d (W t).B (W t').B *
      (bundleUnitL M xfer roots conj keep positive d W t ⊗ₖ (1 : Matrix (W t').B.L (W t').B.L ℂ)) =
      ((1 : Matrix (BundleAmb M xfer roots conj keep positive d W t') (BundleAmb M xfer roots conj keep positive d W t') ℂ)
          ⊗ₖ bundleUnitL M xfer roots conj keep positive d W t) *
        (shoreFamily M).framePassage (bundleAmbCarrier M xfer roots conj keep positive d W t') bundleSort *
        ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ
          bundleEmbL M xfer roots conj keep positive d W t') := by
    rw [Matrix.mul_assoc, bundleCross_unitMap M xfer roots conj keep positive d lxfer W t t', ← Matrix.mul_assoc,
      kron_comm_mul, Matrix.mul_assoc, bundleEmb_tauPair, ← Matrix.mul_assoc]
  rw [bundleRel_kron_one, one_kron_bundleRel, mul_submatrix_cols, hL, openedPassPair_bundle,
    one_kron_reindexEquiv (pairTupEquiv' (shoreFamily M)) (bundleEmbL M xfer roots conj keep positive d W t'),
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **The image of the pair passing a bundle is the pair passing its opened word** (`RelCross`). -/
theorem bundleRel_relCross :
    RelCross (shoreFamily M) (bundleFamily lxfer W) (bundleLetterCarrier M)
      (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
      (bundleCellEquiv M xfer roots conj keep positive d W) (bundleRel M xfer roots conj keep positive d lxfer W) :=
  fun t' t => bundleRel_relCrossL M xfer roots conj keep positive d lxfer W t' t

include lxfer in
/-- **`RelCrossBack` on the labels of the bundles.** -/
theorem bundleRel_relCrossBackL (t' t : ι) :
    ((1 : Matrix (W t).B.L (W t).B.L ℂ) ⊗ₖ bundleEmbL M xfer roots conj keep positive d W t') *
        (bundleCross M xfer roots conj keep positive d (W t).B (W t').B)ᴴ *
        ((1 : Matrix (W t').B.L (W t').B.L ℂ) ⊗ₖ
          (bundleUnitL M xfer roots conj keep positive d W t).submatrix id (pairTupEquiv' (shoreFamily M)).symm) =
      ((bundleUnitL M xfer roots conj keep positive d W t).submatrix id (pairTupEquiv' (shoreFamily M)).symm ⊗ₖ
          (1 : Matrix (BundleAmb M xfer roots conj keep positive d W t') (BundleAmb M xfer roots conj keep positive d W t') ℂ)) *
        (openedPassPair (shoreFamily M) (bundleLetterCarrier M)
            (bundleCellWord M xfer roots conj keep positive d W t')).submatrix
          (Prod.map id (bundleCellEquiv M xfer roots conj keep positive d W t'))
          (Prod.map (bundleCellEquiv M xfer roots conj keep positive d W t') id) *
        (bundleEmbL M xfer roots conj keep positive d W t' ⊗ₖ (1 : Matrix ((shoreFamily M).X false × (shoreFamily M).X true)
          ((shoreFamily M).X false × (shoreFamily M).X true) ℂ)) := by
  have hTu : (bundleCross M xfer roots conj keep positive d (W t).B (W t').B)ᴴ *
      bundleCross M xfer roots conj keep positive d (W t).B (W t').B = 1 :=
    (Corner.bundleCross_unitary M xfer roots conj keep positive d (W t).B (W t').B lxfer).1
  have hτu : bundleTauPair M xfer roots conj keep positive d (W t').B *
      (bundleTauPair M xfer roots conj keep positive d (W t').B)ᴴ = 1 := by
    rw [bundleTauPair_eq M xfer roots conj keep positive d W t']
    exact framePassage_mul_adj _
  have hFu : ((shoreFamily M).framePassage (bundleAmbCarrier M xfer roots conj keep positive d W t') bundleSort)ᴴ *
      (shoreFamily M).framePassage (bundleAmbCarrier M xfer roots conj keep positive d W t') bundleSort = 1 :=
    framePassage_adj_mul _
  have hX := bundleCross_unitMap M xfer roots conj keep positive d lxfer W t t'
  have hE := bundleEmb_tauPair M xfer roots conj keep positive d W t'
  have hXi := adj_of_intertwine _ _ _ _ hX hTu hτu
  have hEi := (adj_of_intertwine _ _ _ _ hE.symm hFu hτu).symm
  have hL : ((1 : Matrix (W t).B.L (W t).B.L ℂ) ⊗ₖ bundleEmbL M xfer roots conj keep positive d W t') *
        (bundleCross M xfer roots conj keep positive d (W t).B (W t').B)ᴴ *
        ((1 : Matrix (W t').B.L (W t').B.L ℂ) ⊗ₖ bundleUnitL M xfer roots conj keep positive d W t) =
      (bundleUnitL M xfer roots conj keep positive d W t ⊗ₖ
          (1 : Matrix (BundleAmb M xfer roots conj keep positive d W t') (BundleAmb M xfer roots conj keep positive d W t') ℂ)) *
        ((shoreFamily M).framePassage (bundleAmbCarrier M xfer roots conj keep positive d W t') bundleSort)ᴴ *
        (bundleEmbL M xfer roots conj keep positive d W t' ⊗ₖ
          (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) := by
    rw [Matrix.mul_assoc, hXi, ← Matrix.mul_assoc, kron_comm_mul', Matrix.mul_assoc, hEi, ← Matrix.mul_assoc]
  have hO := congrArg Matrix.conjTranspose (openedPassPair_bundle M xfer roots conj keep positive d W t')
  rw [conjTranspose_conjTranspose, conjTranspose_submatrix] at hO
  rw [bundleRel_kron_one, one_kron_bundleRel, mul_submatrix_cols, hL, hO,
    kron_one_reindexEquiv (pairTupEquiv' (shoreFamily M)) (bundleEmbL M xfer roots conj keep positive d W t'),
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- **The image of the pair passing back through a bundle is the pair passing back through its opened word**
(`RelCrossBack`), by the inverse passages. -/
theorem bundleRel_relCrossBack :
    RelCrossBack (shoreFamily M) (bundleFamily lxfer W) (bundleLetterCarrier M)
      (bundleEmb M xfer roots conj keep positive d lxfer W) (bundleCellWord M xfer roots conj keep positive d W)
      (bundleCellEquiv M xfer roots conj keep positive d W) (bundleRel M xfer roots conj keep positive d lxfer W) :=
  fun t' t => bundleRel_relCrossBackL M xfer roots conj keep positive d lxfer W t' t

/-- **The functions of the pairs of the bundles act from the right through the presentation**
(`PairRightCarriedOn`, Lemma 15.17). -/
theorem bundleRel_pairRightCarriedOn (Cs : (jointFamily lxfer W).Coords) (O : OuterOpening (shoreFamily M))
    (B : ι → Prop) :
    PairRightCarriedOn (shoreFamily M) (bundleFamily lxfer W) (bundleMixed lxfer W) Cs O (bundleLetterCarrier M)
      (bundleCellWord M xfer roots conj keep positive d W) (bundleEmb M xfer roots conj keep positive d lxfer W)
      (bundleCellEquiv M xfer roots conj keep positive d W) (bundleRel M xfer roots conj keep positive d lxfer W) B :=
  pairRightCarriedOn _ _ _ _ _ _ _ _ _ _ (bundleRel_relRightOn M xfer roots conj keep positive d lxfer W B)
    (bundleRel_relCrossBack M xfer roots conj keep positive d lxfer W)
    (bundleRel_proj M xfer roots conj keep positive d lxfer W)

end Bundles

end SymPlGH.Paper.Section15Steps
