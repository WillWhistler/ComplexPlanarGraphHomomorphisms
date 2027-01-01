module

public import SymPlGH.Paper.Section15BundlesRealisationAlgebraic
public import SymPlGH.Paper.Section15BundlesPartCFamily
public import SymPlGH.Paper.Section15BundlesJointNumbering
public import SymPlGH.Evaluation.Odd.Codes.FrobDiagAlgebraic
public import SymPlGH.Paper.Section15BundlesLegTensorRealisable
public import SymPlGH.Paper.Section15BundlesKeptPassages
public import SymPlGH.Evaluation.Odd.Record.OuterAlgebraic
public import SymPlGH.Paper.Section15ConjPairsAlgebraic
public import SymPlGH.Paper.Section15ConjBundlesProductsRealisable

/-!
# The bundles of Lemma 15.67 as codes with algebraic entries

The bundles of the label wires of the grades, of the centre, of `J` and of `J′` (`partCFamily`) read their labels on
orthonormal bases of the ranges of their realisations with algebraic entries (`ofObject_bundleReal_algebraic`). Every
map of the family is read through these realisations as a realisable map of strings, and the palette is over a number
field, so the passages of the bundles through one another and of the coarse label wires through the bundles have
algebraic entries (`partCCross_algebraic`, `partCMixed_algebraic`); the products are real nonzero multiples of maps of
`𝔉₀` with the conjugate passages, so that their realised multiples, with the special law `m m^* = 1`, have algebraic entries, and so have the
products and the units (`partCProduct_algebraic`, `partCUnit_algebraic`). Hence the family of the bundles has
algebraic entries (`partCFamily_algebraic`; Lemma 15.17, Theorem 13.32(a)(iv)).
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A map read through two scaled isometries with algebraic entries is algebraic when its reading is**:
`R'^* (R' T R^*) R = a' a T`. -/
theorem alg_of_read {A B L L' : Type} [Fintype A] [Fintype B] [Fintype L] [Fintype L'] [DecidableEq L]
    [DecidableEq L'] {R : Matrix A L ℂ} {R' : Matrix B L' ℂ} {a a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hR : Rᴴ * R = a • 1) (hR' : R'ᴴ * R' = a' • 1) (algR : ∀ x y, IsAlgebraic ℚ (R x y))
    (algR' : ∀ x y, IsAlgebraic ℚ (R' x y)) (alga : IsAlgebraic ℚ a) (alga' : IsAlgebraic ℚ a') (T : Matrix L' L ℂ)
    (h : ∀ x y, IsAlgebraic ℚ ((R' * T * Rᴴ) x y)) : ∀ x y, IsAlgebraic ℚ (T x y) := by
  have e : T = (a' * a)⁻¹ • (R'ᴴ * (R' * T * Rᴴ) * R) := by
    rw [show R'ᴴ * (R' * T * Rᴴ) * R = (R'ᴴ * R') * T * (Rᴴ * R) by simp only [Matrix.mul_assoc], hR', hR,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul,
      show (a' * a)⁻¹ * a * a' = 1 by field_simp, one_smul]
  have hinv : IsAlgebraic ℚ ((a' * a)⁻¹) := by
    have := SymPlGH.Paper.AlgebraicIsometry.alg_div isAlgebraic_one (alga'.mul alga)
    rwa [one_div] at this
  intro x y
  rw [e, Matrix.smul_apply, smul_eq_mul]
  exact hinv.mul (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose algR') h) algR x y)

/-- The chart of two strings side by side has algebraic entries when both charts have. -/
theorem WordChart.tensor_chart_algebraic {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr}
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (A : WordChart R X) (B : WordChart R Y)
    (hA : ∀ z x, IsAlgebraic ℚ (A.chart z x)) (hB : ∀ z x, IsAlgebraic ℚ (B.chart z x)) :
    ∀ z x, IsAlgebraic ℚ ((A.tensor B).chart z x) := fun z x => by
  show IsAlgebraic ℚ (A.chart _ x.1 * B.chart _ x.2)
  exact (hA _ _).mul (hB _ _)

/-- A realisable map between strings with algebraic charts has algebraic entries. -/
theorem WordChart.Realisable.algebraic {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr}
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {A : WordChart R X} {B : WordChart R Y}
    {f : Matrix Y X ℂ} (h : A.Realisable B f) (hA : ∀ z x, IsAlgebraic ℚ (A.chart z x))
    (hB : ∀ z x, IsAlgebraic ℚ (B.chart z x)) : ∀ y x, IsAlgebraic ℚ (f y x) :=
  bank_entries_algebraic _ A.iso B.iso hA hB h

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

variable {hpc : IsPlace M bundleSort pc}

/-- The realisation of a bundle is an isometry up to its scale `ν_X`. -/
theorem bundleData_real_gram (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) :
    (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)ᴴ *
        bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii =
      (((placeScale pair B.X.word : ℝ) : ℂ)) • 1 :=
  (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1.2.1

theorem bundleData_scale_ne (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) : (((placeScale pair B.X.word : ℝ) : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr
    (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc B.X B.i B.hi B.hii).1.1.ne'

/-- **The realisations of the bundles of Lemma 15.67 have algebraic entries.** -/
theorem partC_real_algebraic (j : PartCIndex) :
    ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc
      (partCFamily M xfer roots conj keep positive d hpc j).B.X (partCFamily M xfer roots conj keep positive d hpc j).B.i
      (partCFamily M xfer roots conj keep positive d hpc j).B.hi
      (partCFamily M xfer roots conj keep positive d hpc j).B.hii a b) := by
  rcases j with b | _ | (_ | _)
  · exact ofObject_bundleReal_algebraic M xfer roots conj keep positive d (gradeLabelRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep b)
  · exact ofObject_bundleReal_algebraic M xfer roots conj keep positive d (centreRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep)
  · exact conjPairsBundle_real_algebraic M xfer roots conj keep positive d hpc
  · exact ofObject_bundleReal_algebraic M xfer roots conj keep positive d (pairLoopsRange M d bundleSort pc
      (fun T => Corner.bothSidesFP M xfer roots conj keep positive d bundleSort hpc (padded T)) xfer conj keep true)

/-- **The passage of a coarse label wire through a bundle with an algebraic realisation is algebraic**: read through
the realisation it is realisable (Lemma 15.57). -/
theorem bundleCodePass_algebraic (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (hρ : ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii a b)) (b : Bool) :
    ∀ p p', IsAlgebraic ℚ ((bundleCodeCarrier M xfer roots conj keep positive d B).pass b p p') := by
  obtain ⟨-, -, hre, heq⟩ := (bundle_wire_coarse M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).2.1 b
  set ρ := bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii with hρdef
  have hg := bundleData_real_gram M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) B
  have hν := bundleData_scale_ne M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) B
  have hνa := placeScale_algebraic M B.X.word
  have hA := WordChart.tensor_chart_algebraic _ _ (shoreListChart_algebraic M ![b])
    (bundleWordChart_algebraic M (realPow (wordLen B.X.word)))
  have hB := WordChart.tensor_chart_algebraic _ _ (bundleWordChart_algebraic M (realPow (wordLen B.X.word)))
    (shoreListChart_algebraic M ![b])
  have hread := hre.algebraic hA hB
  have hτ := alg_of_read (R := (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ ρ)
    (R' := ρ ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) hν hν
    (by rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hg,
      Matrix.kronecker_smul, Matrix.one_kronecker_one])
    (by rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hg,
      Matrix.smul_kronecker, Matrix.one_kronecker_one])
    (SymPlGH.AlgEntries.kronecker SymPlGH.AlgEntries.one hρ) (SymPlGH.AlgEntries.kronecker hρ SymPlGH.AlgEntries.one)
    hνa hνa _ (by rwa [conjTranspose_kronecker, conjTranspose_one])
  rw [heq] at hτ
  intro p p'
  have := hτ (Prod.map id (oneTupEquiv b).symm p) (Prod.map (oneTupEquiv b).symm id p')
  simp only [Matrix.submatrix_apply] at this
  obtain ⟨p1, p2⟩ := p
  obtain ⟨p1', p2'⟩ := p'
  exact this

/-- The Gram of the realisation of two bundles side by side. -/
theorem bundleData_real_gram_kron (B B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc) :
    (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii ⊗ₖ
        bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii)ᴴ *
      (bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii ⊗ₖ
        bundleReal M xfer roots conj keep positive d hpc B'.X B'.i B'.hi B'.hii) =
      ((((placeScale pair B.X.word : ℝ) : ℂ)) * (((placeScale pair B'.X.word : ℝ) : ℂ))) • 1 := by
  rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    bundleData_real_gram M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) B,
    bundleData_real_gram M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive) (d := d) B',
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]

/-- **The passages of bundles with algebraic realisations through one another are algebraic**: read through the
realisations they are realisable (Lemma 15.57, Lemma 15.67). -/
theorem bundleCross_algebraic (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (hρ : ∀ j, ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi
      (W j).B.hii a b)) (j j' : ι) :
    ∀ p p', IsAlgebraic ℚ (bundleCross M xfer roots conj keep positive d (W j).B (W j').B p p') := by
  obtain ⟨-, hre⟩ := (bundles_one_numbering M lxfer W).2.1 j j'
  have hA := WordChart.tensor_chart_algebraic _ _ (bundleWordChart_algebraic M (realPow (wordLen (W j).B.X.word)))
    (bundleWordChart_algebraic M (realPow (wordLen (W j').B.X.word)))
  have hB := WordChart.tensor_chart_algebraic _ _ (bundleWordChart_algebraic M (realPow (wordLen (W j').B.X.word)))
    (bundleWordChart_algebraic M (realPow (wordLen (W j).B.X.word)))
  have hread := hre.algebraic hA hB
  have hν := bundleData_scale_ne M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (W j).B
  have hν' := bundleData_scale_ne M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (W j').B
  have ha := placeScale_algebraic M (W j).B.X.word
  have ha' := placeScale_algebraic M (W j').B.X.word
  refine alg_of_read (mul_ne_zero hν hν') (mul_ne_zero hν' hν)
    (bundleData_real_gram_kron M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (W j).B (W j').B)
    (bundleData_real_gram_kron M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (W j').B (W j).B)
    (SymPlGH.AlgEntries.kronecker (hρ j) (hρ j')) (SymPlGH.AlgEntries.kronecker (hρ j') (hρ j))
    (ha.mul ha') (ha'.mul ha) _ fun x y => ?_
  have h := hread x y
  rw [Matrix.smul_apply, smul_eq_mul] at h
  have hc : IsAlgebraic ℚ ((((placeScale pair (W j).B.X.word * placeScale pair (W j').B.X.word : ℝ) : ℂ))) := by
    rw [Complex.ofReal_mul]; exact ha.mul ha'
  have hc0 : (((placeScale pair (W j).B.X.word * placeScale pair (W j').B.X.word : ℝ) : ℂ)) ≠ 0 := by
    rw [Complex.ofReal_mul]; exact mul_ne_zero hν hν'
  have := hc.mul h
  rwa [← mul_assoc, mul_inv_cancel₀ hc0, one_mul] at this

/-- **The products of the bundles of Lemma 15.67 are real nonzero multiples of maps of `𝔉₀` with the conjugate
passages**: the multipliers `r^{-1/2}`, `√c` of the label wires of the grades, the centre and `J`, and for
`J′ = J̄` the real multiplier of `J` (Lemma 15.66). -/
theorem partC_mul_F0_real (j : PartCIndex) :
    ∃ c : ℂ, c ≠ 0 ∧ star c = c ∧ F0MapC ((partCFamily M xfer roots conj keep positive d hpc j).B.juxt
      (partCFamily M xfer roots conj keep positive d hpc j).B).X (partCFamily M xfer roots conj keep positive d hpc j).B.X
      (c • (partCFamily M xfer roots conj keep positive d hpc j).m) := by
  rcases j with b | _ | (_ | _)
  · have hr : (0 : ℝ) < fineRank d b := by exact_mod_cast (d.D b).size_pos (d.root b)
    exact ⟨(((Real.sqrt (fineRank d b) : ℝ) : ℂ))⁻¹, inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hr).ne'),
      by rw [star_inv₀, Complex.star_def, Complex.conj_ofReal], F0MapC.ofF0Map (gradeLabelMul_F0 xfer conj keep b)⟩
  · refine ⟨_, centreScale_sqrt_ne M xfer roots conj keep positive d hpc, by rw [Complex.star_def, Complex.conj_ofReal],
      F0MapC.ofF0Map ?_⟩
    show F0Map _ _ (_ • centreMul M xfer roots conj keep positive d hpc)
    unfold centreMul
    rw [smul_smul, mul_inv_cancel₀ (centreScale_sqrt_ne M xfer roots conj keep positive d hpc), one_smul]
    exact centreMul₀_F0 xfer conj keep
  · exact conjPairsBundle_mul_F0C_real M xfer roots conj keep positive d hpc
  · refine ⟨_, pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true,
      by rw [Complex.star_def, Complex.conj_ofReal], F0MapC.ofF0Map ?_⟩
    show F0Map _ _ (_ • pairLoopsBundleMul M xfer roots conj keep positive d hpc true)
    unfold pairLoopsBundleMul
    rw [smul_smul, mul_inv_cancel₀ (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc true), one_smul]
    exact pairsMul₀_F0 xfer conj keep true

/-- **The product of a bundle is algebraic** when its realisation is and its product is a real nonzero multiple of a
map of `𝔉₀` with the conjugate passages: the realised multiple is realisable, and the special law `m m^* = 1` makes
the square of the multiplier algebraic. -/
theorem bundleProduct_algebraic (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc)
    (hρ : ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc W.B.X W.B.i W.B.hi W.B.hii a b))
    (hc : ∃ c : ℂ, c ≠ 0 ∧ star c = c ∧ F0MapC (W.B.juxt W.B).X W.B.X (c • W.m)) :
    ∀ a p, IsAlgebraic ℚ (bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml a p) := by
  obtain ⟨c, hc0, hcr, hF⟩ := hc
  have hre := bundleProduct_realisableC M xfer roots conj keep positive d hpc W.B W.hU hF (c • W.ml)
    (W.hml.smul' M c)
  have hA := WordChart.tensor_chart_algebraic _ _ (bundleWordChart_algebraic M (realPow (wordLen W.B.X.word)))
    (bundleWordChart_algebraic M (realPow (wordLen W.B.X.word)))
  have hread := hre.algebraic hA (bundleWordChart_algebraic M (realPow (wordLen W.B.X.word)))
  have hν := bundleData_scale_ne M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) W.B
  have ha := placeScale_algebraic M W.B.X.word
  have hcμ := alg_of_read (mul_ne_zero hν hν) hν
    (bundleData_real_gram_kron M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) W.B W.B)
    (bundleData_real_gram M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) W.B)
    (SymPlGH.AlgEntries.kronecker hρ hρ) hρ (ha.mul ha) ha _ hread
  rw [Matrix.smul_mul] at hcμ
  set μ := bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml with hμ
  have hsp : μ * μᴴ = 1 := W.frob.special
  intro a p
  have hcc : IsAlgebraic ℚ c := by
    have h := SymPlGH.AlgEntries.mul hcμ (SymPlGH.AlgEntries.conjTranspose hcμ) a a
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hsp, smul_smul, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, hcr] at h
    exact IsAlgebraic.of_pow (n := 2) two_pos (by rw [pow_two]; exact h)
  have hinv : IsAlgebraic ℚ c⁻¹ := by
    have := SymPlGH.Paper.AlgebraicIsometry.alg_div isAlgebraic_one hcc
    rwa [one_div] at this
  have h := hinv.mul (hcμ a p)
  rwa [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at h

/-- **The unit of a bundle is algebraic** when its realisation and its product are: a nonzero multiple of it is
realisable from the empty string, and the unit law fixes the multiplier. -/
theorem bundleUnit_algebraic (lxfer : LocalToFine D period M.X hl hr)
    (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj)
      (keep := keep) (positive := positive) (d := d) hpc)
    (hρ : ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc W.B.X W.B.i W.B.hi W.B.hii a b))
    (hμ : ∀ a p, IsAlgebraic ℚ (bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml a p)) :
    ∀ a u, IsAlgebraic ℚ (bundleUnitVec M xfer roots conj keep positive d hpc W.B W.fl a u) := by
  obtain ⟨c, hc0, hF⟩ := W.hu
  have hre := bundleUnitVec_realisable M xfer roots conj keep positive d hpc lxfer W.B hF (c • W.fl)
    (W.hfl.smul' M c)
  have hE : ∀ z x, IsAlgebraic ℚ ((emptyWord (R := FramedCyclicPresentation.localPalette D period)).chart z x) :=
    fun _ _ => isAlgebraic_one
  have hread := hre.algebraic hE (bundleWordChart_algebraic M (realPow (wordLen W.B.X.word)))
  have hν := bundleData_scale_ne M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) W.B
  have ha := placeScale_algebraic M W.B.X.word
  set η := bundleUnitVec M xfer roots conj keep positive d hpc W.B W.fl with hη
  have he : (Matrix.of fun x (_ : Unit) => (((c • W.fl) * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
      fun _ => (1 : ℂ)) x) = c • η := by
    ext x u
    simp only [hη, bundleUnitVec, Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.smul_mulVec, Pi.smul_apply]
  rw [he] at hread
  have hcη := alg_of_read (R := (1 : Matrix Unit Unit ℂ)) one_ne_zero hν (by rw [conjTranspose_one, Matrix.one_mul,
      one_smul])
    (bundleData_real_gram M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) W.B)
    SymPlGH.AlgEntries.one hρ isAlgebraic_one ha (c • η) (by rwa [conjTranspose_one, Matrix.mul_one])
  have hlu : bundleProductMap M xfer roots conj keep positive d hpc W.B W.U W.ml * insertLeftUnit η = 1 :=
    W.frob.leftUnit
  have hins : insertLeftUnit (c • η) = c • insertLeftUnit η := by
    ext p x
    simp only [insertLeftUnit, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      id, mul_assoc]
  intro a u
  have hcc : IsAlgebraic ℚ c := by
    have h := SymPlGH.AlgEntries.mul (N := insertLeftUnit (c • η)) hμ (fun p x => by
      show IsAlgebraic ℚ ((c • η) p.1 () * (1 : Matrix W.B.L W.B.L ℂ) p.2 x)
      exact (hcη _ _).mul (SymPlGH.AlgEntries.one _ _)) a a
    rw [hins, Matrix.mul_smul, hlu, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact h
  have hinv : IsAlgebraic ℚ c⁻¹ := by
    have := SymPlGH.Paper.AlgebraicIsometry.alg_div isAlgebraic_one hcc
    rwa [one_div] at this
  have h := hinv.mul (hcη a u)
  rwa [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at h

/-- **The family of the bundles of Lemma 15.67 has algebraic entries** (Lemma 15.17, Theorem 13.32(a)(iv)): the products,
the units and the passages of the bundles through one another. -/
theorem partCFamily_algebraic (lxfer : LocalToFine D period M.X hl hr) :
    (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)).Algebraic where
  P _ := SymPlGH.AlgEntries.one
  m j := bundleProduct_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) _ (partC_real_algebraic M xfer roots conj keep positive d j)
    (partC_mul_F0_real M xfer roots conj keep positive d j)
  η j := bundleUnit_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) lxfer _ (partC_real_algebraic M xfer roots conj keep positive d j)
    (bundleProduct_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) _ (partC_real_algebraic M xfer roots conj keep positive d j)
      (partC_mul_F0_real M xfer roots conj keep positive d j))
  T j j' := bundleCross_algebraic M xfer roots conj keep positive d lxfer _
    (partC_real_algebraic M xfer roots conj keep positive d) j j'

/-- **The passages of the coarse label wires through the bundles of Lemma 15.67 have algebraic entries.** -/
theorem partCMixed_algebraic (lxfer : LocalToFine D period M.X hl hr) :
    ∀ s t p p', IsAlgebraic ℚ ((bundleMixed lxfer (partCFamily M xfer roots conj keep positive d hpc)).mix s t p p') :=
  fun s t => bundleCodePass_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) _ (partC_real_algebraic M xfer roots conj keep positive d t) s

/-- **The passage of a bundle with an algebraic realisation through one leg is algebraic**: read through the
realisation on the tensor product it is realisable (Lemma 15.57). -/
theorem bundleLegOne_algebraic (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (hρ : ∀ j, ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi
      (W j).B.hii a b)) (b : Bool) (t : ι) :
    ∀ p p', IsAlgebraic ℚ ((bundleLegOne M lxfer W b).pass t p p') := by
  have hre := bundleLeg_tensor_realisable M xfer roots conj keep positive d (W t).B lxfer b
  have hleg : ∀ z x, IsAlgebraic ℚ (((shoreKindCharts M).legWord b).chart z x) :=
    SymPlGH.Record.Direct.physicalPinChart_algebraic _
  have hread := hre.algebraic
    (WordChart.tensor_chart_algebraic _ _ (bundleWordChart_algebraic M (realPow (wordLen (W t).B.X.word))) hleg)
    (WordChart.tensor_chart_algebraic _ _ hleg (bundleWordChart_algebraic M (realPow (wordLen (W t).B.X.word))))
  have hν := bundleData_scale_ne M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (W t).B
  have ha := placeScale_algebraic M (W t).B.X.word
  have hg := bundleData_real_gram M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (W t).B
  refine alg_of_read (R := bundleReal M xfer roots conj keep positive d hpc (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii ⊗ₖ
      (1 : Matrix (Fin q) (Fin q) ℂ))
    (R' := (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
      bundleReal M xfer roots conj keep positive d hpc (W t).B.X (W t).B.i (W t).B.hi (W t).B.hii) hν hν
    (by rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hg,
      Matrix.smul_kronecker, Matrix.one_kronecker_one])
    (by rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hg,
      Matrix.kronecker_smul, Matrix.one_kronecker_one])
    (SymPlGH.AlgEntries.kronecker (hρ t) SymPlGH.AlgEntries.one)
    (SymPlGH.AlgEntries.kronecker SymPlGH.AlgEntries.one (hρ t)) ha ha _ fun x y => ?_
  have h := ha.mul (hread x y)
  rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hν, one_mul] at h
  rwa [conjTranspose_kronecker, conjTranspose_one]

include M in
/-- The normalized sources of the legs have algebraic entries. -/
theorem legSource_algebraic (b : Bool) : ∀ i j, IsAlgebraic ℚ (legSource (D := D) b i j) := by
  have hcore : ∀ i j, IsAlgebraic ℚ (core D.presentation i j) := fun i j =>
    isAlgebraic_complexEmbedding_record _ _
  intro i j
  cases b
  · exact (hadamardClassScale_algebraic (Fin q)).mul (SymPlGH.AlgEntries.star (hcore i j))
  · exact (hadamardClassScale_algebraic (Fin q)).mul (hcore i j)

/-- **The passages of the bundles through the left carriers of the kept grades are algebraic.** -/
theorem bundlePassW_algebraic (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (hρ : ∀ j, ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi
      (W j).B.hii a b)) (m : Charged.KeptGrade period) : (bundlePassW M lxfer W m).Algebraic :=
  fun t p p' => bundleLegOne_algebraic M xfer roots conj keep positive d lxfer W hρ _ t p p'

/-- **The passages of the bundles through the right carriers of the kept grades are algebraic**: the passages through
the legs carried back along the normalized source. -/
theorem bundlePassV_algebraic (lxfer : LocalToFine D period M.X hl hr) {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc)
    (hρ : ∀ j, ∀ a b, IsAlgebraic ℚ (bundleReal M xfer roots conj keep positive d hpc (W j).B.X (W j).B.i (W j).B.hi
      (W j).B.hii a b)) (m : Charged.KeptGrade period) : (bundlePassV M lxfer W m).Algebraic := fun t p p' => by
  rw [bundlePassV_pass]
  unfold transportCodePassage
  have hU := legSource_algebraic M (D := D) (keptLeg m)
  exact SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul
    (SymPlGH.AlgEntries.kronecker (SymPlGH.AlgEntries.conjTranspose hU) SymPlGH.AlgEntries.one)
    (bundleLegOne_algebraic M xfer roots conj keep positive d lxfer W hρ _ t))
    (SymPlGH.AlgEntries.kronecker SymPlGH.AlgEntries.one (SymPlGH.AlgEntries.conjTranspose
      (SymPlGH.AlgEntries.conjTranspose hU))) p p'

/-- The passages of the bundles of Lemma 15.67 through the right carriers of the kept grades are algebraic. -/
theorem partCPassV_algebraic (lxfer : LocalToFine D period M.X hl hr) (m : Charged.KeptGrade period) :
    (bundlePassV M lxfer (partCFamily M xfer roots conj keep positive d hpc) m).Algebraic :=
  bundlePassV_algebraic M xfer roots conj keep positive d lxfer _ (partC_real_algebraic M xfer roots conj keep positive d) m

/-- The passages of the bundles of Lemma 15.67 through the left carriers of the kept grades are algebraic. -/
theorem partCPassW_algebraic (lxfer : LocalToFine D period M.X hl hr) (m : Charged.KeptGrade period) :
    (bundlePassW M lxfer (partCFamily M xfer roots conj keep positive d hpc) m).Algebraic :=
  bundlePassW_algebraic M xfer roots conj keep positive d lxfer _ (partC_real_algebraic M xfer roots conj keep positive d) m

end SymPlGH.Paper.Section15Steps
