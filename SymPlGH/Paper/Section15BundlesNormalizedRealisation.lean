module

public import SymPlGH.Paper.Section15StepsBundlesWireLemma
public import SymPlGH.Paper.AlgebraicIsometryOfProjection
public import SymPlGH.Paper.Section15StepsBundlesLongerListsAssembled

/-!
# The bundle read on an orthonormal basis of the range of its realisation

The realisation `ρ_X` of the bundle of an object of grade zero (Lemma 15.57) depends on the isometry `i` onto the
projection of its lift only through a right factor: for two such isometries, `ρ_X(i') = ρ_X(i) i^* i'`
(`bundleReal_gauge`). With `ρ_X^* ρ_X = ν_X` and `ν_X^{-1} ρ_X ρ_X^*` a realisable projection, the isometry `i` may be
taken so that `ρ_X = √ν_X A` for an isometry `A` onto that projection with algebraic entries whenever the projection
has them (`normIso`, `bundleReal_normIso`): the labels of the bundle are an orthonormal basis of the range of its
realisation (Theorem 13.32(a)(iv)).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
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
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The range projection of a scaled isometry: `ρ^* ρ = ν` makes `ν^{-1} ρ ρ^*` a projection of trace `dim`. -/
theorem scaledRange_proj {A L : Type} [Fintype A] [DecidableEq A] [Fintype L] [DecidableEq L] (ρ : Matrix A L ℂ)
    {ν : ℝ} (hν : 0 < ν) (h : ρᴴ * ρ = (ν : ℂ) • 1) :
    (((ν : ℂ)⁻¹) • (ρ * ρᴴ))ᴴ = ((ν : ℂ)⁻¹) • (ρ * ρᴴ) ∧
      (((ν : ℂ)⁻¹) • (ρ * ρᴴ)) * (((ν : ℂ)⁻¹) • (ρ * ρᴴ)) = ((ν : ℂ)⁻¹) • (ρ * ρᴴ) ∧
      (((ν : ℂ)⁻¹) • (ρ * ρᴴ)).trace = (Fintype.card L : ℂ) := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc ρᴴ, h, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
  · rw [Matrix.trace_smul, Matrix.trace_mul_comm, h, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hν', one_mul]

omit [NeZero period] [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
theorem bundleGauge_kron_apply {R Gm L L' : Type} [Fintype Gm] [DecidableEq Gm] [Fintype L] (N : Matrix R (Gm × L) ℂ)
    (V : Matrix L L' ℂ) (r : R) (m : Gm) (x : L') :
    (N * ((1 : Matrix Gm Gm ℂ) ⊗ₖ V)) r (m, x) = ∑ y, N r (m, y) * V y x := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single m]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- **The realisation of a bundle on the range of another isometry** (Lemma 15.57): `ρ_X(i') = ρ_X(i) i^* i'`. -/
theorem bundleReal_gauge (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
    (i : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L ℂ)
    (hi : iᴴ * i = 1)
    (hii : i * iᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []))
    (i' : Matrix (X.Xo × (((shoreFamily M).Tup bundleSort × strType q [false]) ×
      ((shoreFamily M).Tup bundleSort × strType q [true]))) L' ℂ)
    (hi' : i'ᴴ * i' = 1)
    (hii' : i' * i'ᴴ = hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])) :
    bundleReal M xfer roots conj keep positive d hpc X i' hi' hii' =
      bundleReal M xfer roots conj keep positive d hpc X i hi hii * (iᴴ * i') := by
  have hφ : (liftPhi pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []) i')ᴴ =
      (liftPhi pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []) i)ᴴ *
        ((1 : Matrix ((shoreFamily M).Tup bundleSort × strType q [true])
          ((shoreFamily M).Tup bundleSort × strType q [true]) ℂ) ⊗ₖ (iᴴ * i')) := by
    simp only [liftPhi, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_assoc i, hii, ← hii',
      Matrix.mul_assoc, hi', Matrix.mul_one]
  have e' : ((bundleLift M xfer roots conj keep positive d hpc X i' hi' hii').Λ.φ)ᴴ =
      (liftPhi pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []) i')ᴴ := rfl
  have e : ((bundleLift M xfer roots conj keep positive d hpc X i hi hii).Λ.φ)ᴴ =
      (liftPhi pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []) i)ᴴ := rfl
  unfold bundleReal realOf
  rw [Matrix.mul_assoc _ (liftEncoding _)]
  congr 1
  unfold liftEncoding
  ext a x
  erw [e', e, hφ]
  generalize iᴴ * i' = W
  simp only [Matrix.of_apply, bundleGauge_kron_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The projection of the lift of an object at the place of `𝒪`. -/
abbrev bundleProj (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :=
  hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass [])

theorem bundleProj_herm (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :
    (bundleProj M xfer roots conj keep positive d hpc X)ᴴ = bundleProj M xfer roots conj keep positive d hpc X :=
  hostPiFull_herm (longerHostHyps M xfer roots conj keep positive d bundleSort hpc X)

theorem bundleProj_idem (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :
    bundleProj M xfer roots conj keep positive d hpc X * bundleProj M xfer roots conj keep positive d hpc X =
      bundleProj M xfer roots conj keep positive d hpc X :=
  hostPiFull_idem (longerHostHyps M xfer roots conj keep positive d bundleSort hpc X)

/-- The realisation of the bundle on the fixed isometry `isoMat` onto the projection of the lift. -/
abbrev bundleReal₀ (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :=
  bundleReal M xfer roots conj keep positive d hpc X
    (SymPlGH.Decision.Spaces.Pair.isoMat (bundleProj M xfer roots conj keep positive d hpc X))
    (SymPlGH.Decision.Spaces.Pair.isoMat_spec (bundleProj_herm M xfer roots conj keep positive d hpc X)
      (bundleProj_idem M xfer roots conj keep positive d hpc X)).1
    (SymPlGH.Decision.Spaces.Pair.isoMat_spec (bundleProj_herm M xfer roots conj keep positive d hpc X)
      (bundleProj_idem M xfer roots conj keep positive d hpc X)).2

theorem bundleReal₀_realisation (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :
    0 < placeScale pair X.word ∧
      (bundleReal₀ M xfer roots conj keep positive d hpc X)ᴴ * bundleReal₀ M xfer roots conj keep positive d hpc X =
        ((placeScale pair X.word : ℝ) : ℂ) • 1 := by
  obtain ⟨⟨h0, h1, -, -⟩, -⟩ := longer_baseRealisation M xfer roots conj keep positive d (s := bundleSort) hpc X
    (SymPlGH.Decision.Spaces.Pair.isoMat (bundleProj M xfer roots conj keep positive d hpc X))
    (SymPlGH.Decision.Spaces.Pair.isoMat_spec (bundleProj_herm M xfer roots conj keep positive d hpc X)
      (bundleProj_idem M xfer roots conj keep positive d hpc X)).1
    (SymPlGH.Decision.Spaces.Pair.isoMat_spec (bundleProj_herm M xfer roots conj keep positive d hpc X)
      (bundleProj_idem M xfer roots conj keep positive d hpc X)).2
  exact ⟨h0, h1⟩

/-- The range projection `ν_X^{-1} ρ_X ρ_X^*` of the realisation of the bundle. -/
abbrev bundleRangeProj (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :=
  (((placeScale pair X.word : ℝ) : ℂ)⁻¹) •
    (bundleReal₀ M xfer roots conj keep positive d hpc X * (bundleReal₀ M xfer roots conj keep positive d hpc X)ᴴ)

theorem bundleRangeProj_spec (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :
    (bundleRangeProj M xfer roots conj keep positive d hpc X)ᴴ = bundleRangeProj M xfer roots conj keep positive d hpc X ∧
      bundleRangeProj M xfer roots conj keep positive d hpc X * bundleRangeProj M xfer roots conj keep positive d hpc X =
        bundleRangeProj M xfer roots conj keep positive d hpc X ∧
      (bundleRangeProj M xfer roots conj keep positive d hpc X).trace =
        ((SymPlGH.Decision.Spaces.Pair.isoRank (bundleProj M xfer roots conj keep positive d hpc X) : ℕ) : ℂ) := by
  obtain ⟨h0, h1⟩ := bundleReal₀_realisation M xfer roots conj keep positive d hpc X
  have := scaledRange_proj _ h0 h1
  rw [Fintype.card_fin] at this
  exact this

open Classical in
/-- **The unitary change of basis to an orthonormal basis of the range of the realisation**: `ν^{-1/2} ρ_0^* A`, `A` an
isometry onto the range projection, with algebraic entries when the projection has them. -/
def normChange (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :
    Matrix (Fin (SymPlGH.Decision.Spaces.Pair.isoRank (bundleProj M xfer roots conj keep positive d hpc X)))
      (Fin (SymPlGH.Decision.Spaces.Pair.isoRank (bundleProj M xfer roots conj keep positive d hpc X))) ℂ :=
  if h : ∀ a b, IsAlgebraic ℚ (bundleRangeProj M xfer roots conj keep positive d hpc X a b) then
    (((Real.sqrt (placeScale pair X.word) : ℝ) : ℂ)⁻¹) • ((bundleReal₀ M xfer roots conj keep positive d hpc X)ᴴ *
      (SymPlGH.Paper.AlgebraicIsometry.exists_isometry_of_trace _ _
        (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).1
        (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.1 h
        (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.2).choose)
  else 1

theorem normChange_unitary (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :
    (normChange M xfer roots conj keep positive d hpc X)ᴴ * normChange M xfer roots conj keep positive d hpc X = 1 := by
  unfold normChange
  split_ifs with h
  · obtain ⟨hA1, hA2, -⟩ := (SymPlGH.Paper.AlgebraicIsometry.exists_isometry_of_trace _ _
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).1
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.1 h
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.2).choose_spec
    generalize (SymPlGH.Paper.AlgebraicIsometry.exists_isometry_of_trace _ _
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).1
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.1 h
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.2).choose = A at hA1 hA2 ⊢
    obtain ⟨h0, -⟩ := bundleReal₀_realisation M xfer roots conj keep positive d hpc X
    have hs : (((Real.sqrt (placeScale pair X.word) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (placeScale pair X.word) : ℝ) : ℂ)⁻¹) =
        (((placeScale pair X.word : ℝ) : ℂ))⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h0.le]
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀, Complex.star_def, Complex.conj_ofReal, hs, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ A,
      ← Matrix.mul_smul, ← Matrix.smul_mul]
    show Aᴴ * (bundleRangeProj M xfer roots conj keep positive d hpc X * A) = 1
    rw [← hA2, Matrix.mul_assoc, hA1, Matrix.mul_one, hA1]
  · rw [conjTranspose_one, Matrix.one_mul]

/-- **The isometry onto the projection of the lift with an orthonormal realisation**: `i = i_0 V` for the change of
basis `V` (`normChange`). -/
abbrev normIso (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :=
  SymPlGH.Decision.Spaces.Pair.isoMat (bundleProj M xfer roots conj keep positive d hpc X) *
    normChange M xfer roots conj keep positive d hpc X

theorem normIso_spec (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T))) :
    (normIso M xfer roots conj keep positive d hpc X)ᴴ * normIso M xfer roots conj keep positive d hpc X = 1 ∧
      normIso M xfer roots conj keep positive d hpc X * (normIso M xfer roots conj keep positive d hpc X)ᴴ =
        hostPiFull pc ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) (X.pass []) := by
  obtain ⟨h1, h2⟩ := SymPlGH.Decision.Spaces.Pair.isoMat_spec (bundleProj_herm M xfer roots conj keep positive d hpc X)
    (bundleProj_idem M xfer roots conj keep positive d hpc X)
  have hV := normChange_unitary M xfer roots conj keep positive d hpc X
  have hV' := mul_eq_one_comm.mp hV
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (SymPlGH.Decision.Spaces.Pair.isoMat _), h1,
      Matrix.one_mul, hV]
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (normChange _ _ _ _ _ _ _ _ _), hV', Matrix.one_mul, h2]

/-- **The realisation of the bundle on `normIso` has algebraic entries** when the range projection of the realisation
and the scale `ν_X` are algebraic: `ρ_X = ν^{-1/2} ρ_0 ρ_0^* A = ν^{-1/2} (ν Q) A`. -/
theorem bundleReal_normIso_algebraic (hpc : IsPlace M bundleSort pc)
    (X : GradeZeroRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)))
    (hQ : ∀ a b, IsAlgebraic ℚ (bundleRangeProj M xfer roots conj keep positive d hpc X a b))
    (hν : IsAlgebraic ℚ (((placeScale pair X.word : ℝ) : ℂ))) :
    ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc X
      (normIso M xfer roots conj keep positive d hpc X) (normIso_spec M xfer roots conj keep positive d hpc X).1
      (normIso_spec M xfer roots conj keep positive d hpc X).2 a b) := by
  obtain ⟨h1, h2⟩ := SymPlGH.Decision.Spaces.Pair.isoMat_spec (bundleProj_herm M xfer roots conj keep positive d hpc X)
    (bundleProj_idem M xfer roots conj keep positive d hpc X)
  obtain ⟨h0, -⟩ := bundleReal₀_realisation M xfer roots conj keep positive d hpc X
  rw [bundleReal_gauge M xfer roots conj keep positive d hpc X _ h1 h2]
  change ∀ a b, IsAlgebraic ℚ ((bundleReal₀ M xfer roots conj keep positive d hpc X *
    ((SymPlGH.Decision.Spaces.Pair.isoMat (bundleProj M xfer roots conj keep positive d hpc X))ᴴ *
      (SymPlGH.Decision.Spaces.Pair.isoMat (bundleProj M xfer roots conj keep positive d hpc X) *
        normChange M xfer roots conj keep positive d hpc X))) a b)
  rw [← Matrix.mul_assoc _ (SymPlGH.Decision.Spaces.Pair.isoMat _), h1, Matrix.one_mul]
  unfold normChange
  rw [dite_eq_left_of_eq_true (eq_true hQ)]
  obtain ⟨-, -, hA⟩ := (SymPlGH.Paper.AlgebraicIsometry.exists_isometry_of_trace _ _
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).1
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.1 hQ
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.2).choose_spec
  generalize (SymPlGH.Paper.AlgebraicIsometry.exists_isometry_of_trace _ _
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).1
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.1 hQ
      (bundleRangeProj_spec M xfer roots conj keep positive d hpc X).2.2).choose = A at hA ⊢
  have hν0 : ((placeScale pair X.word : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
  have hρρ : bundleReal₀ M xfer roots conj keep positive d hpc X * (bundleReal₀ M xfer roots conj keep positive d hpc X)ᴴ
      = ((placeScale pair X.word : ℝ) : ℂ) • bundleRangeProj M xfer roots conj keep positive d hpc X := by
    rw [bundleRangeProj, smul_smul, mul_inv_cancel₀ hν0, one_smul]
  have hs : IsAlgebraic ℚ (((Real.sqrt (placeScale pair X.word) : ℝ) : ℂ)) := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [pow_two, ← Complex.ofReal_mul, Real.mul_self_sqrt h0.le]
    exact hν
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, hρρ, Matrix.smul_mul]
  intro a b
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul]
  have hinv : IsAlgebraic ℚ ((((Real.sqrt (placeScale pair X.word) : ℝ) : ℂ))⁻¹) := by
    have := SymPlGH.Paper.AlgebraicIsometry.alg_div isAlgebraic_one hs
    rwa [one_div] at this
  exact hinv.mul (hν.mul (SymPlGH.AlgEntries.mul hQ hA a b))

end SymPlGH.Paper.Section15Steps
