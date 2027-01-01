module

public import SymPlGH.Paper.Section15CutsGradeCornerCross
public import SymPlGH.Paper.Section15CutsGradeCornerTwist
public import SymPlGH.Paper.Section15CutsGradeCornerF0
public import SymPlGH.Paper.Section15BundlesGradeLabelProducts

@[expose] public section

/-!
# Lemma 15.67(a): the grade labels of the two sides taken together

The label wires of the grades of the two sides, `𝒜_R` on `F_R F_R^∨` and `𝒜_L` on `F_L F_L^∨`, juxtaposed, form the
object `𝒜_R ⊗ 𝒜_L` of grade zero, read in the pairs `e_γ ⊗ e_δ` of their labels. Its product interchanges the two middle
factors by their passage and then uses the products of the two label wires, `(m_R ⊗ m_L)(1 ⊗ c_{L,R} ⊗ 1)`, and its unit
is `u_R ⊗ u_L`; in the labels this is the twisted product of the two COPY codes through `σ_{L R}`
(`gradeLabelCross_pair`), a special dagger Frobenius algebra (`pairMulMat_laws`).

* `gradePairMul`, `gradePairUnit`: the product and the unit;
* `gradePairMul_F0`: **the product is a nonzero multiple of a map of `𝔉₀`**, the composite of the reassociations, the
  passage `c_{L,R}` and the products of the two sides.

Paper: Lemma 15.67(a); Lemma 15.27(iii); Lemma 15.43.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Objects

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

set_option hygiene false in
local notation "Rg" => gradeLabelRange M d sort pc FP xfer conj keep true

set_option hygiene false in
local notation "Lg" => gradeLabelRange M d sort pc FP xfer conj keep false

set_option hygiene false in
local notation:70 X:71 " ⊠ " Y:71 => GradeZeroRange.juxt xfer conj keep X Y

variable (d) in
/-- **The product of the grade labels taken together** (Lemma 15.67(a)): `(m_R ⊗ m_L)(1 ⊗ σ_{L R} ⊗ 1)`, on the pairs
of labels of the two sides. -/
abbrev gradePairMul :
    Matrix (Fin (fineCount d true) × Fin (fineCount d false))
      ((Fin (fineCount d true) × Fin (fineCount d false)) × (Fin (fineCount d true) × Fin (fineCount d false))) ℂ :=
  FrobCodeFamily.pairMulMat d.codeFamily false true

variable (d) in
/-- **The unit of the grade labels taken together**: `u_R ⊗ u_L`. -/
abbrev gradePairUnit : Matrix (Fin (fineCount d true) × Fin (fineCount d false)) Unit ℂ :=
  FrobCodeFamily.pairUnitMat d.codeFamily false true

/-- The entries of the product of the grade labels taken together. -/
theorem gradePairMul_apply (x a a' : Fin (fineCount d true)) (y b b' : Fin (fineCount d false)) :
    gradePairMul d (x, y) ((a, b), (a', b')) = if x = a ∧ y = b' then d.codeFamily.cross false true (x, y) (b, a') else 0 :=
  FrobCodeFamily.pairMulMat_apply d.codeFamily false true x a a' y b b'

/-- **The grade labels taken together are a special dagger Frobenius algebra.** -/
theorem gradePair_laws : SpecialDaggerFrobeniusMatrix (gradePairMul d) (gradePairUnit d) 1 :=
  FrobCodeFamily.pairMulMat_laws d.codeFamily false true

/-- The identity is a map of `𝔉₀`. -/
theorem f0Map_one' (X : GradeZeroRange M d sort pc FP) : F0Map X X 1 :=
  ⟨1, FineMap.id _, by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.mul_one, X.iso]⟩

/-- **A change of juxtaposition is a map of `𝔉₀`**: for two juxtapositions `XY`, `XY'` of `X` and `Y`, `j'^* j`. -/
theorem f0Map_rejuxt {X Y XY XY' : GradeZeroRange M d sort pc FP} {j : Matrix (X.Xo × Y.Xo) XY.Xo ℂ}
    {j' : Matrix (X.Xo × Y.Xo) XY'.Xo ℂ} (hj : IsJuxt X Y XY j) (hj' : IsJuxt X Y XY' j') : F0Map XY XY' (j'ᴴ * j) := by
  have h := F0Map.juxt' (f0Map_one' X) (f0Map_one' Y) hj hj'
  rwa [Matrix.one_kronecker_one, Matrix.mul_one] at h

/-- **The passage of the label wire of `𝒜_L` through that of `𝒜_R` is `σ_{L R}`.** -/
theorem gradeLabel_cross_LR : (Lg).cross (Rg) = d.codeFamily.cross false true :=
  gradeLabelCross_pair false true

/-- **The product of the grade labels taken together is a nonzero multiple of a map of `𝔉₀`** (Lemma 15.67(a)): the
composite of the reassociations of `(𝒜_R 𝒜_L)(𝒜_R 𝒜_L)`, the passage `c_{L,R}` of the middle factors and the products
of the two sides, scaled by `r_R^{-1/2} r_L^{-1/2}`. -/
theorem gradePairMul_F0 (lxfer : SymPlGH.Evaluation.Odd.Record.LocalToFine D period M.X hl hr) :
    F0Map ((Rg ⊠ Lg) ⊠ (Rg ⊠ Lg)) (Rg ⊠ Lg)
      (((((Real.sqrt (fineRank d true) : ℝ) : ℂ))⁻¹ * (((Real.sqrt (fineRank d false) : ℝ) : ℂ))⁻¹) • gradePairMul d) := by
  have h1 := f0Map_rejuxt (isJuxt_assoc xfer conj keep Rg Lg (Rg ⊠ Lg))
    (GradeZeroRange.juxt_isJuxt xfer conj keep Rg (Lg ⊠ (Rg ⊠ Lg)))
  have h2 := f0Map_rejuxt (GradeZeroRange.juxt_isJuxt xfer conj keep Lg (Rg ⊠ Lg)) (isJuxt_assoc xfer conj keep Lg Rg Lg)
  have h2' := F0Map.juxt' (f0Map_one' Rg) h2 (GradeZeroRange.juxt_isJuxt xfer conj keep Rg (Lg ⊠ (Rg ⊠ Lg)))
    (GradeZeroRange.juxt_isJuxt xfer conj keep Rg ((Lg ⊠ Rg) ⊠ Lg))
  have h3 := F0Map_cross lxfer (GradeZeroRange.juxt_isJuxt xfer conj keep Lg Rg)
    (GradeZeroRange.juxt_isJuxt xfer conj keep Rg Lg)
  have h3' := F0Map.juxt' h3 (f0Map_one' Lg) (GradeZeroRange.juxt_isJuxt xfer conj keep (Lg ⊠ Rg) Lg)
    (GradeZeroRange.juxt_isJuxt xfer conj keep (Rg ⊠ Lg) Lg)
  have h3'' := F0Map.juxt' (f0Map_one' Rg) h3' (GradeZeroRange.juxt_isJuxt xfer conj keep Rg ((Lg ⊠ Rg) ⊠ Lg))
    (GradeZeroRange.juxt_isJuxt xfer conj keep Rg ((Rg ⊠ Lg) ⊠ Lg))
  have h4 := f0Map_rejuxt (isJuxt_assoc xfer conj keep Rg Lg Lg) (GradeZeroRange.juxt_isJuxt xfer conj keep Rg (Lg ⊠ Lg))
  have h4' := F0Map.juxt' (f0Map_one' Rg) h4 (GradeZeroRange.juxt_isJuxt xfer conj keep Rg ((Rg ⊠ Lg) ⊠ Lg))
    (GradeZeroRange.juxt_isJuxt xfer conj keep Rg (Rg ⊠ (Lg ⊠ Lg)))
  have h5 := f0Map_rejuxt (GradeZeroRange.juxt_isJuxt xfer conj keep Rg (Rg ⊠ (Lg ⊠ Lg)))
    (isJuxt_assoc xfer conj keep Rg Rg (Lg ⊠ Lg))
  have h6 := F0Map.juxt' (gradeLabelMul_F0 xfer conj keep true) (gradeLabelMul_F0 xfer conj keep false)
    (GradeZeroRange.juxt_isJuxt xfer conj keep (Rg ⊠ Rg) (Lg ⊠ Lg)) (GradeZeroRange.juxt_isJuxt xfer conj keep Rg Lg)
  have h := ((((h1.comp' h2').comp' h3'').comp' h4').comp' h5).comp' h6
  convert h using 1
  rw [gradeLabel_cross_LR]
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  rw [mul_assocPerm, mul_submatrix_id_right', ← Matrix.mul_kronecker_mul, Matrix.one_mul, mul_assocPerm_conj,
    mul_submatrix_id_right', ← Matrix.mul_kronecker_mul, Matrix.one_mul, assocPerm_mul, assocPerm_conj_mul]
  ext ⟨x, y⟩ ⟨⟨a, b⟩, ⟨a', b'⟩⟩
  rw [Matrix.smul_apply, gradePairMul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id, Matrix.smul_apply,
    smul_eq_mul, gradeLabelMul, coordinateCopy, Matrix.conjTranspose_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Matrix.one_apply, Prod.mk.injEq]
  simp only [star_ite, star_one, star_zero, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h1 : x = a <;> by_cases h2 : y = b' <;> simp [h1, h2, eq_comm]

end Objects

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The unit object is its own juxtaposition with itself.** -/
theorem isJuxt_unitRange (hpc : IsPlace M bundleSort pc) :
    IsJuxt (unitRange M xfer roots conj keep positive d hpc) (unitRange M xfer roots conj keep positive d hpc)
      (unitRange M xfer roots conj keep positive d hpc) (Matrix.of fun _ _ => 1) := by
  have hU : Unique (unitRange M xfer roots conj keep positive d hpc).Xo := inferInstanceAs (Unique Unit)
  have hW : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  refine ⟨?_, ?_, rfl, ?_⟩
  · ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim a b]
  · ext a b
    simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim a b]
  · ext a b
    simp [Matrix.mul_apply, unitRange, Matrix.one_apply, Subsingleton.elim (α := stringWire d []) _ b]

/-- **The unit of the grade labels taken together is a nonzero multiple of a map of `𝔉₀`**: `u_R ⊗ u_L`, the units
of the two sides juxtaposed. -/
theorem gradePairUnit_F0 (hpc : IsPlace M bundleSort pc) :
    ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X
      ((gradeLabelBundle M xfer roots conj keep positive d hpc true).juxt
        (gradeLabelBundle M xfer roots conj keep positive d hpc false)).X (c • gradePairUnit d) := by
  obtain ⟨cR, hcR, hR⟩ := gradeLabelBundle_unit_F0 M xfer roots conj keep positive d hpc true
  obtain ⟨cL, hcL, hL⟩ := gradeLabelBundle_unit_F0 M xfer roots conj keep positive d hpc false
  have h := F0Map.juxt' hR hL (isJuxt_unitRange M xfer roots conj keep positive d hpc)
    (BundleData.juxt_isJuxt (gradeLabelBundle M xfer roots conj keep positive d hpc true)
      (gradeLabelBundle M xfer roots conj keep positive d hpc false))
  refine ⟨cR * cL, mul_ne_zero hcR hcL, ?_⟩
  suffices e : (cR * cL) • gradePairUnit d = (1 : Matrix (Fin (fineCount d true) × Fin (fineCount d false))
      (Fin (fineCount d true) × Fin (fineCount d false)) ℂ)ᴴ * ((cR • gradeLabelUnit d true) ⊗ₖ (cL • gradeLabelUnit d false)) *
        Matrix.of fun _ _ => 1 by
    rw [e]; exact h
  ext ⟨x, y⟩ ⟨⟩
  simp [Matrix.mul_apply, FrobCodeFamily.pairUnitMat, gradeLabelUnit, onesCol, SymPlGH.Record.Direct.unitColumn,
    Matrix.kroneckerMap_apply]

end Bundles

end SymPlGH.Paper.Section15Steps
