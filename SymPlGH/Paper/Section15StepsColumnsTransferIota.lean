module

public import SymPlGH.Paper.Section15StepsStringsTransferIota
public import SymPlGH.Paper.Section15StepsColumnsTransfer

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.36 (7e) on the other side: the embedding of the transfer wire of the mirror leg

The embedding `ι = r₁(p) r₃(p) (1 ⊗ δ ⊗ δ)` of the transfer wire `𝒥' = (A' A')^p` into the string
`V_(R,1) V_(R,-1) V_(R,1) V_(R,-1)`, read in the coordinates of `𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'`, with the lists of the
coarse classes of rows and the fine classes of columns:

* `iotaV_isometryC`, `rangeProj_isOrthProjectionC`: `n_L ι` is an isometry and `Q_ι = n_L² ι ι^*` a projection;
* `host_cornerR`, `host_corner_commC`: on the matrices of `Y'` the passage of the host `Z'` is `ĉ'`;
* `transferAnchor_transparentC`, `transferAmbPass_unitaryC`, `transferAmbPass_rowUnitC`: the passage `c_{𝒱'}` and its
  transparent anchor;
* `transfer_range_stepC`, `transferPass_lawsC`, `transferSeed_transparentC`: the range step and the passage
  `c_{𝒥'}` of the fine classes of columns through the transfer wire.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- The reference class `csup` of the coarse classes of columns, as a label of the code `false`. -/
abbrev refCC : (outerCodeFamily _ _ M.hL M.hR).X false := charts.left.referenceClass

/-- The entries `B_V(a, b)` of the passage of the coarse classes of columns through `Vᵛ`. -/
abbrev blockVC (a b : (outerCodeFamily _ _ M.hL M.hR).X false) : Matrix (Fin q) (Fin q) ℂ :=
  passageBlock (M.Rv.pass false) a b

/-- The entries `B_1(a, b)` of the passage of the coarse classes of columns through `V`. -/
abbrev block1C (a b : (outerCodeFamily _ _ M.hL M.hR).X false) : Matrix (Fin q) (Fin q) ℂ :=
  passageBlock (M.R1.pass false) a b

/-- The graded summand of `r₁(p)`. -/
abbrev junction1PartC (x : (outerCodeFamily _ _ M.hL M.hR).X false) :
    Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  (blockVC M (refCC M) x)ᴴ ⊗ₖ (1 : Matrix (Fin q × (Fin q × Fin q)) _ ℂ)

/-- The graded summand of `r₃(p)`. -/
def junction3PartC (x : (outerCodeFamily _ _ M.hL M.hR).X false) :
    Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  Matrix.of fun a b => (passageBlock ((M.Rv.tensor (M.R1.tensor M.Rv)).pass false) (refCC M) x)ᴴ
      (a.1, (a.2.1, a.2.2.1)) (b.1, (b.2.1, b.2.2.1)) * (if a.2.2.2 = b.2.2.2 then 1 else 0)

/-- The copying `δ ⊗ δ : A ⊗ A → Vᵛ V Vᵛ V`. -/
def deltaTwoC : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × Fin q) ℂ :=
  Matrix.of fun a j => deltaMat q (a.1, a.2.1) j.1 * deltaMat q (a.2.2.1, a.2.2.2) j.2

theorem junction1_gradC (k : ℕ) (r : Fin k) :
    junction1C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r (junction1PartC M) := by
  ext a b
  rw [junction1C, Matrix.of_apply, adjRight_grad (outerCodeFamily _ _ M.hL M.hR) (listL k) r M.Rv
    (refCC M)]
  simp only [gradMat, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, Matrix.one_apply, mul_assoc]

theorem junction3_gradC (k : ℕ) (r : Fin k) :
    junction3C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r (junction3PartC M) := by
  ext a b
  rw [junction3C, Matrix.of_apply, adjRight_grad (outerCodeFamily _ _ M.hL M.hR) (listL k) r
    (M.Rv.tensor (M.R1.tensor M.Rv)) (refCC M)]
  simp only [gradMat, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, junction3PartC, Matrix.of_apply,
    mul_assoc]

theorem delta_gradC (k : ℕ) (r : Fin k) :
    (Matrix.of fun (a : AmbCoordC M k) (j : (outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) =>
      (if a.1 = j.1 then (1 : ℂ) else 0) * deltaMat q (a.2.1, a.2.2.1) j.2.1 *
        deltaMat q (a.2.2.2.1, a.2.2.2.2) j.2.2) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r (fun _ => deltaTwoC (q := q)) := by
  rw [gradMat_const]
  ext a j
  simp [deltaTwoC, Matrix.one_apply, mul_assoc]

theorem iota_gradC (k : ℕ) (r : Fin k) :
    transferIotaC M k r = gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
      (fun x => junction1PartC M x * junction3PartC M x * deltaTwoC (q := q)) := by
  rw [transferIotaC, junction1_gradC, junction3_gradC, delta_gradC M k r, gradMat_mul]
  erw [gradMat_mul]

include M in
theorem blockV_starC (a b : (outerCodeFamily _ _ M.hL M.hR).X false) (i j : Fin q) :
    star (blockVC M a b i j) = blockVC M a b j i := by
  have h := congrFun (congrFun ((M.Rv.magic false).hermitian a b).eq j) i
  simpa [Matrix.conjTranspose_apply] using h

include M in
theorem block1_starC (a b : (outerCodeFamily _ _ M.hL M.hR).X false) (i j : Fin q) :
    star (block1C M a b i j) = block1C M a b j i := by
  have h := congrFun (congrFun ((M.R1.magic false).hermitian a b).eq j) i
  simpa [Matrix.conjTranspose_apply] using h

theorem blockV_hermC (a b : (outerCodeFamily _ _ M.hL M.hR).X false) : (blockVC M a b)ᴴ = blockVC M a b :=
  ((M.Rv.magic false).hermitian a b).eq

/-- `r₃(p)` summand by summand: `∑_{h, h'} B_V(h, x) ⊗ B_1(h', h) ⊗ B_V(c, h') ⊗ 1`. -/
theorem junction3Part_eqC (x : (outerCodeFamily _ _ M.hL M.hR).X false) :
    junction3PartC M x = ∑ h, ∑ h', blockVC M h x ⊗ₖ (block1C M h' h ⊗ₖ
      (blockVC M (refCC M) h' ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) := by
  ext a b
  simp only [junction3PartC, Matrix.of_apply, Matrix.conjTranspose_apply, Carrier.tensor_pass,
    passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, star_sum, star_mul',
    Matrix.one_apply, Finset.sum_mul]
  have sV : ∀ a b i j, star (passageBlock (M.Rv.pass false) a b i j) = passageBlock (M.Rv.pass false) a b j i :=
    blockV_starC M
  have s1 : ∀ a b i j, star (passageBlock (M.R1.pass false) a b i j) = passageBlock (M.R1.pass false) a b j i :=
    block1_starC M
  simp only [sV, s1, Finset.sum_mul, Finset.mul_sum, blockVC, block1C]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => by ring

/-- The product `r₁(p) r₃(p)` summand by summand. -/
abbrev midPartC (x : (outerCodeFamily _ _ M.hL M.hR).X false) :
    Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  ∑ h', blockVC M (refCC M) x ⊗ₖ (block1C M h' (refCC M) ⊗ₖ
      (blockVC M (refCC M) h' ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)))

theorem one_fourC : (1 : Matrix (Fin q × (Fin q × Fin q)) (Fin q × (Fin q × Fin q)) ℂ) =
    (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  simp

theorem junction13C (x : (outerCodeFamily _ _ M.hL M.hR).X false) :
    junction1PartC M x * junction3PartC M x = midPartC M x := by
  rw [junction3Part_eqC, junction1PartC, blockV_hermC, one_fourC, Matrix.mul_sum]
  simp only [Matrix.mul_sum, ← mul_kronecker_mul, Matrix.one_mul, (M.Rv.magic false).columnProduct,
    ite_kronecker', zero_kronecker]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_ite_eq]; simp

theorem junction31C (x : (outerCodeFamily _ _ M.hL M.hR).X false) :
    junction3PartC M x * junction1PartC M x = midPartC M x := by
  rw [junction3Part_eqC, junction1PartC, blockV_hermC, one_fourC, Matrix.sum_mul]
  simp only [Matrix.sum_mul, ← mul_kronecker_mul, Matrix.mul_one, (M.Rv.magic false).columnProduct,
    ite_kronecker', zero_kronecker]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.sum_ite_eq']; simp

theorem midPart_idemC (x : (outerCodeFamily _ _ M.hL M.hR).X false) : midPartC M x * midPartC M x = midPartC M x := by
  simp only [midPartC, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, Matrix.mul_one,
    (M.Rv.magic false).rowProduct, (M.R1.magic false).columnProduct, ite_kronecker', kronecker_ite',
    zero_kronecker, kronecker_zero, if_true]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp

theorem deltaTwo_applyC (a : Fin q × (Fin q × (Fin q × Fin q))) (j : Fin q × Fin q) :
    (deltaTwoC (q := q)) a j = if a = (j.1, (j.1, (j.2, j.2))) then 1 else 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨j1, j2⟩ := j
  simp only [deltaTwoC, Matrix.of_apply, deltaMat, coordinateCopy, Prod.mk.injEq]
  by_cases h1 : a1 = j1 <;> by_cases h2 : a2 = j1 <;> by_cases h3 : a3 = j2 <;> by_cases h4 : a4 = j2 <;>
    simp [h1, h2, h3, h4]

theorem deltaTwo_sandwichC
    (X : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ) (j j' : Fin q × Fin q) :
    ((deltaTwoC (q := q))ᴴ * X * (deltaTwoC (q := q))) j j' =
      X (j.1, (j.1, (j.2, j.2))) (j'.1, (j'.1, (j'.2, j'.2))) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, deltaTwo_applyC, apply_ite star, star_one, star_zero,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

theorem transferIota_eqC (k : ℕ) (r : Fin k) :
    transferIotaC M k r =
      junction1C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)) *
        junction3C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)) *
        (Matrix.of fun (a : AmbCoordC M k) (j : (outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) =>
          (if a.1 = j.1 then (1 : ℂ) else 0) * deltaMat q (a.2.1, a.2.2.1) j.2.1 *
            deltaMat q (a.2.2.2.1, a.2.2.2.2) j.2.2) := rfl

/-- **`r₁(p)` is self-adjoint.** -/
theorem junction1_selfAdjointC (k : ℕ) (r : Fin k) :
    (junction1C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)))ᴴ =
      junction1C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)) := by
  have h := adjRight_selfAdjoint (outerCodeFamily _ _ M.hL M.hR) (listL k) r M.Rv (refCC M) M.flipsL
  ext a b
  have e := congrFun (congrFun h (a.1, a.2.1)) (b.1, b.2.1)
  rw [Matrix.conjTranspose_apply] at e ⊢
  simp only [junction1C, Matrix.of_apply, star_mul', ← e]
  by_cases hab : a.2.2 = b.2.2
  · simp [hab]
  · simp [hab, Ne.symm hab]

/-- **`r₃(p)` is self-adjoint.** -/
theorem junction3_selfAdjointC (k : ℕ) (r : Fin k) :
    (junction3C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)))ᴴ =
      junction3C M k (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)) := by
  have h := adjRight_selfAdjoint (outerCodeFamily _ _ M.hL M.hR) (listL k) r (M.Rv.tensor (M.R1.tensor M.Rv))
    (refCC M) M.flipsL
  ext a b
  have e := congrFun (congrFun h (a.1, (a.2.1, (a.2.2.1, a.2.2.2.1)))) (b.1, (b.2.1, (b.2.2.1, b.2.2.2.1)))
  rw [Matrix.conjTranspose_apply] at e ⊢
  simp only [junction3C, Matrix.of_apply, star_mul', ← e]
  by_cases hab : a.2.2.2.2 = b.2.2.2.2
  · simp [hab]
  · simp [hab, Ne.symm hab]

/-- The scalar `|S|/q = 1/n_R`. -/
abbrev transferScaleC : ℂ := (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹

theorem delta_midPart_deltaC (x : (outerCodeFamily _ _ M.hL M.hR).X false) :
    (deltaTwoC (q := q))ᴴ * midPartC M x * deltaTwoC (q := q) = (transferScaleC (pair := pair) (q := q)) ^ 2 • 1 := by
  ext ⟨j1, j2⟩ ⟨j1', j2'⟩
  rw [deltaTwo_sandwichC]
  have hd : ∀ h' (y : Fin q), blockVC M (refCC M) h' y y = transferScaleC (pair := pair) (q := q) :=
    fun h' y => Rv_leftBlock_out_diag M h' y
  have hs := congrFun (congrFun ((M.R1.magic false).columnSum (refCC M)) j1) j1'
  simp only [Matrix.sum_apply] at hs
  simp only [midPartC, Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h2 : j2 = j2'
  · subst h2
    simp only [hd, Matrix.one_apply_eq, mul_one]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hs]
    by_cases h1 : j1 = j1'
    · subst h1; simp [hd, sq]
    · simp [h1]
  · simp [h2]

/-- **`ι^* ι = (|S|/q)² = n_R^{-2}`** (Lemma 15.36): `n_R ι` is an isometry. -/
theorem iota_isometryC (k : ℕ) (r : Fin k) :
    (transferIotaC M k r)ᴴ * transferIotaC M k r = (transferScaleC (pair := pair) (q := q)) ^ 2 • 1 := by
  have hstar : (transferIotaC M k r)ᴴ = gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
      (fun x => (deltaTwoC (q := q))ᴴ * (junction3PartC M x * junction1PartC M x)) := by
    rw [transferIota_eqC, conjTranspose_mul, conjTranspose_mul, junction1_selfAdjointC, junction3_selfAdjointC,
      delta_gradC M k r, gradMat_const, conjTranspose_kronecker, conjTranspose_one, ← gradMat_const,
      junction1_gradC, junction3_gradC, gradMat_mul]
    erw [gradMat_mul]
  rw [hstar, iota_gradC]
  erw [gradMat_mul]
  have e : ∀ x, (deltaTwoC (q := q))ᴴ * (junction3PartC M x * junction1PartC M x) *
      (junction1PartC M x * junction3PartC M x * deltaTwoC (q := q)) = (transferScaleC (pair := pair) (q := q)) ^ 2 • 1 := by
    intro x
    rw [junction31C, ← Matrix.mul_assoc, junction13C,
      Matrix.mul_assoc ((deltaTwoC (q := q))ᴴ) (midPartC M x) (midPartC M x), midPart_idemC, delta_midPart_deltaC]
  simp only [e, gradMat_const, Matrix.kronecker_smul, Matrix.one_kronecker_one]

/-- The regrouping of the string `Vᵛ V Vᵛ V` into two strings `Vᵛ V`. -/
def regroupTwoC : Fin q × (Fin q × (Fin q × Fin q)) ≃ (Fin q × Fin q) × (Fin q × Fin q) where
  toFun a := ((a.1, a.2.1), (a.2.2.1, a.2.2.2))
  invFun b := (b.1.1, (b.1.2, (b.2.1, b.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

theorem deltaTwo_eqC : (deltaTwoC (q := q)) = (deltaMat q ⊗ₖ deltaMat q).submatrix (regroupTwoC (q := q)) id := by
  ext a j; rfl

/-- The entry `B(c, c)` of the passage of the coarse classes of columns through `(Vᵛ V)(Vᵛ V)`, regrouped. -/
abbrev blockFourC : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  (passageBlock (((M.Rv.tensor M.R1).tensor (M.Rv.tensor M.R1)).pass false) (refCC M) (refCC M)).submatrix
    (regroupTwoC (q := q)) (regroupTwoC (q := q))

/-- **`δ ⊗ δ` is natural**: `(δ ⊗ δ) B_{AA}(c, c) = B_{(VᵛV)(VᵛV)}(c, c) (δ ⊗ δ)`. -/
theorem deltaTwo_blockC :
    (deltaTwoC (q := q)) * passageBlock ((M.AR.tensor M.AR).pass false) (refCC M) (refCC M) =
      blockFourC M * deltaTwoC (q := q) := by
  have h := (Carrier.Hom.kron M.copyRvR1_hom M.copyRvR1_hom) false (refCC M) (refCC M)
  ext a j
  have e := congrFun (congrFun h (regroupTwoC a)) j
  rw [deltaTwo_eqC, blockFourC, Matrix.submatrix_mul_equiv _ _ _ (regroupTwoC (q := q)) id]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id] at e ⊢
  exact e.symm

/-- `B_{(VᵛV)(VᵛV)}(c, c) = ∑_{g, h₁, h₃} B_V(h₁, c) ⊗ B_1(g, h₁) ⊗ B_V(h₃, g) ⊗ B_1(c, h₃)`. -/
theorem blockFour_eqC :
    blockFourC M = ∑ g, ∑ h1, ∑ h3, blockVC M h1 (refCC M) ⊗ₖ (block1C M g h1 ⊗ₖ
      (blockVC M h3 g ⊗ₖ block1C M (refCC M) h3)) := by
  ext a b
  simp only [blockFourC, Matrix.submatrix_apply, regroupTwoC, Equiv.coe_fn_mk, Carrier.tensor_pass,
    passageBlock_successiveCarrierPassage, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h3 _ => by ring

/-- The summand of `ι` on `𝒥`: `B_V(c, c) ⊗ ∑_{h'} B_1(h', c) ⊗ B_V(c, h') ⊗ B_1(c, c)`. -/
abbrev cutPartC : Matrix (Fin q × (Fin q × (Fin q × Fin q))) (Fin q × (Fin q × (Fin q × Fin q))) ℂ :=
  ∑ h', blockVC M (refCC M) (refCC M) ⊗ₖ (block1C M h' (refCC M) ⊗ₖ
      (blockVC M (refCC M) h' ⊗ₖ block1C M (refCC M) (refCC M)))

theorem midPart_blockFourC : midPartC M (refCC M) * blockFourC M = cutPartC M := by
  rw [blockFour_eqC]
  have cV : ∀ a b x : (outerCodeFamily _ _ M.hL M.hR).X false,
      passageBlock (M.Rv.pass false) a x * passageBlock (M.Rv.pass false) b x =
        if a = b then passageBlock (M.Rv.pass false) a x else 0 :=
    fun a b x => (M.Rv.magic false).columnProduct x a b
  have c1 : ∀ a b x : (outerCodeFamily _ _ M.hL M.hR).X false,
      passageBlock (M.R1.pass false) a x * passageBlock (M.R1.pass false) b x =
        if a = b then passageBlock (M.R1.pass false) a x else 0 :=
    fun a b x => (M.R1.magic false).columnProduct x a b
  simp only [midPartC, cutPartC, blockVC, block1C, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, Matrix.one_mul,
    cV, c1, ite_kronecker', kronecker_ite',
    zero_kronecker, kronecker_zero]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, cV, c1, ite_kronecker', kronecker_ite']

theorem transferProj_gradC (k : ℕ) (r : Fin k) :
    transferProjC M k r = gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
      (fun x => if x = refCC M then passageBlock ((M.AR.tensor M.AR).pass false) (refCC M) (refCC M) else 0) := by
  rw [transferProjC, returnProj, adjLeft_grad (W := Fin q × Fin q) (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M) M.flipsL,
    adjRight_grad (outerCodeFamily _ _ M.hL M.hR) (listL k) r (M.AR.tensor M.AR) (refCC M)]
  erw [gradMat_mul]
  congr 1
  funext x
  by_cases hx : x = refCC M
  · subst hx
    rw [if_pos rfl, if_pos rfl, Matrix.one_mul]
    exact ((M.AR.tensor M.AR).magic false).hermitian _ _
  · rw [if_neg hx, if_neg hx, Matrix.zero_mul]

theorem transferIotaJ_eqC (k : ℕ) (r : Fin k) :
    transferIotaJC M k r = transferIotaC M k r * transferProjC M k r := rfl

/-- **`ι` on the transfer wire**: `ι l(p) r(p) = R_c ⊗ (B_V(c,c) ⊗ ∑_{h'} B_1(h',c) ⊗ B_V(c,h') ⊗ B_1(c,c)) (δ ⊗ δ)`. -/
theorem iotaJ_gradC (k : ℕ) (r : Fin k) :
    transferIotaJC M k r = gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
      (fun x => if x = refCC M then cutPartC M * deltaTwoC (q := q) else 0) := by
  rw [transferIotaJ_eqC, iota_gradC, transferProj_gradC]
  erw [gradMat_mul]
  congr 1
  funext x
  by_cases hx : x = refCC M
  · subst hx
    rw [if_pos rfl, if_pos rfl, junction13C, Matrix.mul_assoc, deltaTwo_blockC, ← Matrix.mul_assoc,
      midPart_blockFourC]
  · rw [if_neg hx, if_neg hx, Matrix.mul_zero]

/-! ### The host in the coordinates of `V Vᵛ` -/

/-- The chart `G_L` of the host. -/
abbrev hostGC : Matrix (Fin q × Fin q) (pair.leftSupport × Fin q) ℂ := hostZChartR charts

/-- The entry `B(c, c)` of the passage of the coarse classes of columns through `V Vᵛ`. -/
abbrev blockHostC : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ :=
  passageBlock ((M.R1.tensor M.Rv).pass false) (refCC M) (refCC M)

theorem blockHost_traceC : (blockHostC M).trace = (Fintype.card (pair.leftSupport × Fin q) : ℂ) :=
  M.rightSide.trace_E _

theorem blockHost_eqC : blockHostC M = hostGC (charts := charts) * (hostGC (charts := charts))ᴴ := by
  set B := blockHostC M
  set G := hostGC (charts := charts)
  have hBG : B * G = G := by
    have h := M.chartR_hom false (refCC M) (refCC M)
    rw [M.hostR_point (refCC M), if_pos rfl, Matrix.mul_one] at h
    exact h
  have hBh : Bᴴ = B := ((M.R1.tensor M.Rv).magic false).hermitian _ _
  have hBB : B * B = B := (((M.R1.tensor M.Rv).magic false).rowProduct _ _ _).trans (if_pos rfl)
  have hGG : Gᴴ * G = 1 := M.chartR_iso
  set Pm := G * Gᴴ
  have hBP : B * Pm = Pm := by rw [← Matrix.mul_assoc, hBG]
  have hPB : Pm * B = Pm := by
    have := congrArg conjTranspose hBP
    rwa [conjTranspose_mul, hBh, show Pmᴴ = Pm by simp [Pm, conjTranspose_mul]] at this
  have hPh : Pmᴴ = Pm := by simp [Pm, conjTranspose_mul]
  have hPP : Pm * Pm = Pm := by
    rw [show Pm * Pm = G * (Gᴴ * G) * Gᴴ by simp only [Pm, Matrix.mul_assoc], hGG, Matrix.mul_one]
  have hD : (B - Pm) * (B - Pm) = B - Pm := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hBB, hBP, hPB, hPP]; abel
  have hDh : (B - Pm)ᴴ = B - Pm := by rw [conjTranspose_sub, hBh, hPh]
  have htr : (B - Pm).trace = 0 := by
    rw [trace_sub, blockHost_traceC, trace_mul_comm, hGG, trace_one, sub_self]
  have hz : B - Pm = 0 := by
    apply (trace_conjTranspose_mul_self_eq_zero_iff).mp
    rw [hDh, hD, htr]
  exact sub_eq_zero.mp hz

/-- **`(V Vᵛ)^p = p𝒩 ⊗ Z`** (15.hostp, Lemma 15.35), in the coordinates of `V Vᵛ`: with the lists of `C_R` adjoined,
the projection of the string `V Vᵛ` returning to `p` is `L_p ⊗ G_L G_L^*`. -/
theorem host_returnProjC (k : ℕ) (r : Fin k) :
    returnProj (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.R1.tensor M.Rv)
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)) =
      listLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)) ⊗ₖ
        (hostGC (charts := charts) * (hostGC (charts := charts))ᴴ) := by
  rw [returnProj_place (listL k) (M.R1.tensor M.Rv) r (refCC M) M.flipsL]
  congr 1
  rw [((M.R1.tensor M.Rv).magic false).hermitian _ _ |>.eq]
  exact blockHost_eqC M

/-! ### The range of `ι` lies in `𝒱` -/

/-- The regrouped tensor product `X ⊗ Y` of a matrix on `V Vᵛ` and one on `V`, on `V Vᵛ V`. -/
def regroupKronC (X : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ) (Y : Matrix (Fin q) (Fin q) ℂ) :
    Matrix (Fin q × (Fin q × Fin q)) (Fin q × (Fin q × Fin q)) ℂ :=
  Matrix.of fun a b => X (a.1, a.2.1) (b.1, b.2.1) * Y a.2.2 b.2.2

theorem cutPart_eqC : cutPartC M = blockVC M (refCC M) (refCC M) ⊗ₖ regroupKronC (blockHostC M) (block1C M (refCC M) (refCC M)) := by
  ext a b
  simp only [cutPartC, regroupKronC, blockHostC, Carrier.tensor_pass, passageBlock_successiveCarrierPassage,
    Matrix.sum_apply, kroneckerMap_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun h _ => by ring

/-- The projection `Ξ Ξ^*` onto `𝒱` in the string `Vᵛ V Vᵛ V`: `1 ⊗ Z₀ᵀ ⊗ G_L G_L^* ⊗ Z₀`. -/
theorem ambEmbed_mul_conjTransposeC (k : ℕ) :
    ambEmbedC M k * (ambEmbedC M k)ᴴ = (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
      ((cornerZR charts)ᵀ ⊗ₖ regroupKronC (hostGC (charts := charts) * (hostGC (charts := charts))ᴴ) (cornerZR charts)) := by
  ext a b
  simp only [ambEmbedC, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, kroneckerMap_apply,
    regroupKronC, cornerZ, Matrix.transpose_apply, Fintype.sum_prod_type, Matrix.one_apply, star_mul', star_star,
    apply_ite star, star_one, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  rcases eq_or_ne a.1 b.1 with h | h
  · rw [if_pos h, Finset.sum_eq_single b.1]
    · simp only [if_true, h]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      conv_rhs => enter [2, x]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x3 _ => by
        ring
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ =>
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x3 _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.trans h1.symm) h
    · rfl
    · rfl

/-- **`Ξ Ξ^* = 1 ⊗ (B_V(c,c) ⊗ ∑_{h'} B_1(h',c) ⊗ B_V(c,h') ⊗ B_1(c,c))`**: the projection onto `𝒱` is the summand of
`ι` on `𝒥`. -/
theorem ambEmbed_projC (k : ℕ) :
    ambEmbedC M k * (ambEmbedC M k)ᴴ =
      (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ cutPartC M := by
  rw [ambEmbed_mul_conjTransposeC, cutPart_eqC, ← blockHost_eqC M]
  have e1 : blockVC M (refCC M) (refCC M) = (cornerZR charts)ᵀ := (cornerProjR_block_dual M).1
  have e2 : block1C M (refCC M) (refCC M) = cornerZR charts := (cornerProjR_block M).1
  rw [e1, e2]

theorem cutPart_idemC : cutPartC M * cutPartC M = cutPartC M := by
  have rV : ∀ a x z : (outerCodeFamily _ _ M.hL M.hR).X false,
      passageBlock (M.Rv.pass false) a x * passageBlock (M.Rv.pass false) a z =
        if x = z then passageBlock (M.Rv.pass false) a x else 0 :=
    fun a x z => (M.Rv.magic false).rowProduct a x z
  have r1 : ∀ a x z : (outerCodeFamily _ _ M.hL M.hR).X false,
      passageBlock (M.R1.pass false) a x * passageBlock (M.R1.pass false) a z =
        if x = z then passageBlock (M.R1.pass false) a x else 0 :=
    fun a x z => (M.R1.magic false).rowProduct a x z
  have c1 : ∀ a b x : (outerCodeFamily _ _ M.hL M.hR).X false,
      passageBlock (M.R1.pass false) a x * passageBlock (M.R1.pass false) b x =
        if a = b then passageBlock (M.R1.pass false) a x else 0 :=
    fun a b x => (M.R1.magic false).columnProduct x a b
  simp only [cutPartC, blockVC, block1C, Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, rV, r1, c1,
    ite_kronecker', kronecker_ite', zero_kronecker, kronecker_zero, if_true]
  refine Finset.sum_congr rfl fun h' _ => ?_
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', rV, r1, c1, ite_kronecker', kronecker_ite']

/-- **`ι` maps `𝒥` into `𝒱`**: `Ξ Ξ^* ι l(p) r(p) = ι l(p) r(p)` (Lemma 15.36). -/
theorem ambEmbed_iotaJC (k : ℕ) (r : Fin k) :
    ambEmbedC M k * ((ambEmbedC M k)ᴴ * transferIotaJC M k r) = transferIotaJC M k r := by
  rw [← Matrix.mul_assoc, ambEmbed_projC, ← gradMat_const (outerCodeFamily _ _ M.hL M.hR) (listL k) r, iotaJ_gradC]
  erw [gradMat_mul]
  congr 1
  funext x
  split_ifs
  · rw [← Matrix.mul_assoc, cutPart_idemC]
  · rw [Matrix.mul_zero]

/-! ### The passage through `𝒱` keeps the range of `ι` -/

open SymPlGH.Paper.StepsDualYB (mate mateCup)

/-- The passage `ĉ = (c ⊗ c̄)` of the fine classes of rows through `End(Y) = Y ⊗ Ȳ`. -/
abbrev hatPassC : Matrix ((pair.leftSupport × pair.leftSupport) × pair.leftSupport)
    (pair.leftSupport × (pair.leftSupport × pair.leftSupport)) ℂ :=
  reverseEndPassage (checkerboardMatePassage (cornerPassC M))

theorem hatPass_eqC : hatPassC M = successiveCarrierPassage (cornerPassC M) (mate (cornerPassC M)) := by
  rw [hatPassC, reverseEndPassage, checkerboardMate_twice,
    checkerboardMate_eq_mate _ (cornerPassR_laws M).1.hermitian]

include M in
theorem cornerPass_isPassageC : SymPlGH.Paper.StepsDualYB.IsPassage (cornerPassC M) := by
  obtain ⟨hmagic, -, -, -, -⟩ := cornerPassR_laws M
  exact (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries (cornerPassC M)).2
    ⟨hmagic.hermitian, hmagic.idempotent, hmagic.rowSum, hmagic.columnSum⟩

theorem hatPass_unitaryC : (hatPassC M)ᴴ * hatPassC M = 1 ∧ hatPassC M * (hatPassC M)ᴴ = 1 := by
  have hm := SymPlGH.Paper.StepsDualYB.mate_isPassage (cornerPass_isPassageC M)
  have hc := cornerPass_isPassageC M
  rw [hatPass_eqC]
  exact successiveCarrierPassage_unitary _ _ hc.1 hc.2.1 hm.1 hm.2.1

theorem reverseEnd_checkerboard_map_star {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    (c : Matrix (X × D) (D × X) ℂ) :
    (reverseEndPassage (checkerboardMatePassage c)).map star = reverseEndPassage (checkerboardMatePassage (c.map star)) := by
  ext ⟨⟨x, y⟩, u⟩ ⟨u', ⟨x', y'⟩⟩
  simp only [reverseEndPassage, Matrix.map_apply, successiveCarrierPassage_apply, checkerboardMatePassage,
    Matrix.of_apply, passageBlock, star_sum, star_mul']

include M in
/-- **The chart of the host of the mirror leg read on the corner is a coisometry**: `K' K'^* = 1`. -/
theorem cornerSourceKR_coisometry : cornerSourceKR charts * (cornerSourceKR charts)ᴴ = 1 := by
  have h := M.X.transpose.hostChart_coisometry charts.left charts.leftForm
  simp only at h
  have h' := congrArg (Matrix.map · star) h
  simp only [starMap_mul, kron_map_star, starMap_conjTranspose] at h'
  have e1 : cornerSourceKR charts = (charts.left.maskedSource.map star ⊗ₖ
      (charts.left.maskedSource.map star).map star)ᴴ *
      (outerChartL (core D.presentation)ᵀ (fineIncidence charts.left)).map star := by
    rw [outerChartL_map_star _ _ (fineIncidence_real charts.left)]
    congr 2
  rw [e1]
  convert h' using 1
  ext i j
  simp [Matrix.one_apply, apply_ite (star : ℂ → ℂ)]

include M in
/-- **On the matrices of the corner wire of the mirror leg the passage of the host is `ĉ'`.** -/
theorem host_cornerR :
    (cornerSourceKR charts ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * hostZPassR M *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (cornerSourceKR charts)ᴴ) = hatPassC M := by
  rw [(host_algebraR M 1 0).2.2.2.2.2.2.2, reverseEnd_checkerboard_map_star]

/-- **On the matrices of the corner wire the passage of the host is `ĉ'`**: `c_{Z'} (1 ⊗ K'^*) = (K'^* ⊗ 1) ĉ'`. -/
theorem host_corner_commC : CommutesPass (hatPassC M) (hostZPassR M) (cornerSourceKR charts)ᴴ := by
  have hK : cornerSourceKR charts * (cornerSourceKR charts)ᴴ = 1 := cornerSourceKR_coisometry M
  have hZ := (host_algebraR M 1 0).2.2.2.1
  have hc := host_cornerR M
  refine commutesPass_of_compress hZ (by rwa [conjTranspose_conjTranspose]) (hatPass_unitaryC M).1 ?_
  rw [conjTranspose_conjTranspose]
  exact hc

/-- The two cups `Ω ⊗ Ω` of `Ȳ ⊗ (Y ⊗ Ȳ) ⊗ Y`, in the coordinates `S`. -/
def twoCupsSC : pair.leftSupport × ((pair.leftSupport × pair.leftSupport) × pair.leftSupport) → ℂ :=
  fun v => if v.1 = v.2.1.1 ∧ v.2.1.2 = v.2.2 then 1 else 0

/-- **The two cups are transparent** for the passage through `Ȳ`, `Y`, `Ȳ` and `Y` by `c̄` and `c` alternately. -/
theorem twoCupsS_transparentC :
    Transparent (successiveCarrierPassage (mate (cornerPassC M))
      (successiveCarrierPassage (hatPassC M) (cornerPassC M))) (twoCupsSC (pair := pair)) := by
  obtain ⟨hmagic, -, -, -, -⟩ := cornerPassR_laws M
  set c := cornerPassC M
  set m := mate c
  have hcup := SymPlGH.Paper.Section15Steps.cup_transparent_mate_left hmagic
  have T1 := Transparent.successive hcup hcup
  have s1 : CommutesPass (successiveCarrierPassage (successiveCarrierPassage m c) (successiveCarrierPassage m c))
      (successiveCarrierPassage m (successiveCarrierPassage c (successiveCarrierPassage m c)))
      (Carrier.assocMat pair.leftSupport pair.leftSupport (pair.leftSupport × pair.leftSupport))ᴴ :=
    (commutesPass_assoc m c (successiveCarrierPassage m c)).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have s2 : CommutesPass (successiveCarrierPassage m (successiveCarrierPassage c (successiveCarrierPassage m c)))
      (successiveCarrierPassage m (successiveCarrierPassage (successiveCarrierPassage c m) c))
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ
        Carrier.assocMat pair.leftSupport pair.leftSupport pair.leftSupport) :=
    CommutesPass.passOne.passKron (commutesPass_assoc c m c)
  have T2 := (T1.map s1).map s2
  rw [hatPass_eqC]
  convert T2 using 1
  funext ⟨s1', ⟨⟨s2', s3'⟩, s4'⟩⟩
  rw [one_kronecker_mulVec_apply, assocMat_mulVec_apply]
  rw [assocMat_conjTranspose_mulVec_apply]
  simp only [twoCupsSC, Evaluation.Frames.tensorVec, mateCup, Matrix.of_apply, ite_and]
  by_cases h1 : s1' = s2' <;> simp [h1]

/-- The chart `1 ⊗ K^* ⊗ 1` of `Ȳ ⊗ End(Y) ⊗ Y` in `Ȳ ⊗ Z ⊗ Y`. -/
abbrev cornerChartVC : Matrix (pair.leftSupport × ((pair.leftSupport × Fin q) × pair.leftSupport))
    (pair.leftSupport × ((pair.leftSupport × pair.leftSupport) × pair.leftSupport)) ℂ :=
  (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ ((cornerSourceKR charts)ᴴ ⊗ₖ
    (1 : Matrix pair.leftSupport pair.leftSupport ℂ))

/-- **The anchor of the range step**: `p ⊗ Ω ⊗ Ω` in the coordinates of `𝒱`. -/
def transferAnchorC (k : ℕ) (r : Fin k) : VCoordC M k → ℂ :=
  Evaluation.Frames.tensorVec (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M))
    (cornerChartVC (charts := charts) *ᵥ twoCupsSC (pair := pair))

/-- **The anchor `p ⊗ Ω ⊗ Ω` is transparent** for the passage `c_𝒱` of the fine classes of rows through `𝒱`. -/
theorem transferAnchor_transparentC (k : ℕ) (r : Fin k) :
    Transparent (transferAmbPassC M k) (transferAnchorC M k r) := by
  have hin : Transparent (successiveCarrierPassage (mate (cornerPassC M))
      (successiveCarrierPassage (hostZPassR M) (cornerPassC M))) (cornerChartVC (charts := charts) *ᵥ twoCupsSC (pair := pair)) :=
    (twoCupsS_transparentC M).map (CommutesPass.passOne.passKron ((host_corner_commC M).passKron CommutesPass.passOne))
  have hlist : Transparent (coordinateCodeExchange (D := pair.leftSupport)
      (X := (outerCodeFamily _ _ M.hL M.hR).Tup (listL k)))
      (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M)) := by
    intro a b
    rw [coordinateCodeExchange_block]
    split_ifs <;> simp
  exact hlist.successive hin

/-! ### The anchor lies in the range of `ι` -/

/-- The regrouping of `𝒩 ⊗ Vᵛ V Vᵛ V` with `V Vᵛ` in the middle. -/
def ambRegroupC (k : ℕ) : AmbCoordC M k ≃
    (outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × ((Fin q × Fin q) × Fin q)) where
  toFun a := (a.1, (a.2.1, ((a.2.2.1, a.2.2.2.1), a.2.2.2.2)))
  invFun b := (b.1, (b.2.1, (b.2.2.1.1, (b.2.2.1.2, b.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

theorem ambEmbed_eqC (k : ℕ) : ambEmbedC M k =
    ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ ((cornerUR charts).map star ⊗ₖ
      (hostZChartR charts ⊗ₖ (cornerUR charts)))).submatrix (ambRegroupC M k) id := by
  ext a v
  simp [ambEmbedC, ambRegroupC, Matrix.one_apply, mul_assoc]

/-- **`Ξ` is an isometry.** -/
theorem ambEmbed_conj_mul_selfC (k : ℕ) : (ambEmbedC M k)ᴴ * ambEmbedC M k = 1 := by
  have hU := (cornerUR_laws M).1
  have hUb : ((cornerUR charts).map star)ᴴ * (cornerUR charts).map star = 1 := by
    ext i j
    have h := congrArg (fun A : Matrix pair.leftSupport pair.leftSupport ℂ => star (A i j)) hU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Matrix.map_apply,
      Matrix.one_apply, apply_ite star, star_one, star_zero] at h ⊢
    rw [← h]
  rw [ambEmbed_eqC, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (ambRegroupC M k) id]
  simp only [Matrix.submatrix_id_id, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, hU, hUb, M.chartR_iso, Matrix.one_kronecker_one]

theorem ambEmbed_conj_cutC (k : ℕ) :
    (ambEmbedC M k)ᴴ * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ cutPartC M) =
      (ambEmbedC M k)ᴴ := by
  rw [← ambEmbed_projC, ← Matrix.mul_assoc, ambEmbed_conj_mul_selfC, Matrix.one_mul]

theorem gradMat_iteC {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] (k : ℕ) (r : Fin k)
    (T : Matrix W W' ℂ) :
    gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r (fun x => if x = refCC M then T else 0) =
      gradR (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M) ⊗ₖ T := by
  simp only [gradMat, kronecker_ite', kronecker_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **`ι : 𝒥 → 𝒱` in the coordinates of `𝒱`**: `Ξ^* ι l(p) r(p) = Ξ^* (R_c ⊗ (δ ⊗ δ))`. -/
theorem iotaV_eqC (k : ℕ) (r : Fin k) :
    transferIotaVC M k r = (ambEmbedC M k)ᴴ *
      (gradR (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M) ⊗ₖ deltaTwoC (q := q)) := by
  rw [transferIotaVC, iotaJ_gradC]
  have e := ambEmbed_conj_cutC M k
  have h2 : gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
      (fun x => if x = refCC M then cutPartC M * deltaTwoC (q := q) else 0) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r (fun _ => cutPartC M) *
        gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r (fun x => if x = refCC M then deltaTwoC (q := q) else 0) := by
    erw [gradMat_mul]
    congr 1; funext x; split_ifs <;> simp
  rw [← gradMat_iteC, h2, gradMat_const, ← Matrix.mul_assoc, e, gradMat_iteC]

theorem gradR_refC (k : ℕ) (r : Fin k) :
    gradR (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M) =
      Matrix.diagonal fun z => if z r = refCC M then 1 else 0 := by
  rw [gradR, ← placeOne_central _ _ r _ M.flipsL, placeOne_listLeft _ _ r _ M.flipsL]

theorem deltaTwo_rowSumC (a : Fin q × (Fin q × (Fin q × Fin q))) :
    ∑ j, (deltaTwoC (q := q)) a j = if a.1 = a.2.1 ∧ a.2.2.1 = a.2.2.2 then 1 else 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  rw [Finset.sum_eq_single (a1, a3)]
  · rw [deltaTwo_applyC]
    by_cases h1 : a1 = a2 <;> by_cases h2 : a3 = a4 <;> simp [h1, h2, Prod.ext_iff, eq_comm]
  · intro j _ hj
    rw [deltaTwo_applyC, if_neg]
    intro h
    simp only [Prod.mk.injEq] at h
    exact hj (Prod.ext h.1.symm h.2.2.1.symm)
  · simp

/-- **`ι(w̃_𝒥) = p ⊗ Ω ⊗ Ω`** (15.twocups), read in the coordinates of `𝒱`: the image of the vector
`𝟙 ⊗ 𝟙 ⊗ 𝟙` (whose cut by `l(p) r(p)` is `w̃_𝒥`) is the anchor. -/
theorem iotaV_onesC (k : ℕ) (r : Fin k) : transferIotaVC M k r *ᵥ (fun _ => 1) = transferAnchorC M k r := by
  rw [iotaV_eqC, ← Matrix.mulVec_mulVec, gradR_refC]
  have h1 : (Matrix.diagonal (fun z : (outerCodeFamily _ _ M.hL M.hR).Tup (listL k) => if z r = refCC M then (1 : ℂ) else 0)
      ⊗ₖ deltaTwoC (q := q)) *ᵥ (fun _ => 1) = Evaluation.Frames.tensorVec
        (placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M))
        (fun a => if a.1 = a.2.1 ∧ a.2.2.1 = a.2.2.2 then 1 else 0) := by
    funext ⟨z, a⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.diagonal_apply,
      mul_one, Evaluation.Frames.tensorVec, ite_mul, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Fintype.sum_prod_type', deltaTwo_rowSumC]
    simp only [placeOne, listGamma, slotPoint]
    split_ifs <;> simp
  rw [h1]
  funext ⟨z, ⟨s1, ⟨w, s4⟩⟩⟩
  simp only [transferAnchorC, ambEmbedC, cornerChartVC, twoCupsSC, cornerSourceK, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply,
    Evaluation.Frames.tensorVec, Matrix.mul_apply, Matrix.map_apply, star_mul', star_star, apply_ite star,
    star_one, star_zero, star_sum, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring

/-! ### `Q_ι` is a projection fixing the anchor -/

theorem transferProj_eqC (k : ℕ) (r : Fin k) :
    transferProjC M k r = gradR (outerCodeFamily _ _ M.hL M.hR) (listL k) r (refCC M) ⊗ₖ
      passageBlock ((M.AR.tensor M.AR).pass false) (refCC M) (refCC M) := by
  rw [transferProj_gradC, gradMat_iteC]

theorem transferProj_selfAdjointC (k : ℕ) (r : Fin k) : (transferProjC M k r)ᴴ = transferProjC M k r := by
  rw [transferProj_eqC, conjTranspose_kronecker, ((M.AR.tensor M.AR).magic false).hermitian _ _ |>.eq, gradR_refC,
    diagonal_conjTranspose]
  congr 2
  funext z
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem transferProj_idemC (k : ℕ) (r : Fin k) : transferProjC M k r * transferProjC M k r = transferProjC M k r := by
  rw [transferProj_eqC, ← mul_kronecker_mul, gradR_mul, if_pos rfl,
    (((M.AR.tensor M.AR).magic false).rowProduct _ _ _).trans (if_pos rfl)]

theorem iotaJ_projC (k : ℕ) (r : Fin k) : transferIotaJC M k r * transferProjC M k r = transferIotaJC M k r := by
  rw [transferIotaJ_eqC, Matrix.mul_assoc, transferProj_idemC]

theorem transferScale_ne_zeroC : transferScaleC (pair := pair) (q := q) ≠ 0 := by
  obtain ⟨s⟩ := (inferInstance : Nonempty pair.leftSupport)
  have hq : (q : ℂ) ≠ 0 := by
    have : 0 < q := lt_of_le_of_lt (Nat.zero_le _) s.1.isLt
    exact_mod_cast this.ne'
  have hS : (pair.leftSupport.card : ℂ) ≠ 0 := by
    have : 0 < pair.leftSupport.card := Finset.card_pos.mpr ⟨s.1, s.2⟩
    exact_mod_cast this.ne'
  exact mul_ne_zero hS (inv_ne_zero hq)

/-- **`n_R ι` is an isometry on `𝒥`**: `ι_𝒱^* ι_𝒱 = (|S|/q)² l(p) r(p)`. -/
theorem iotaV_isometryC (k : ℕ) (r : Fin k) :
    (transferIotaVC M k r)ᴴ * transferIotaVC M k r = (transferScaleC (pair := pair) (q := q)) ^ 2 • transferProjC M k r := by
  have h1 : (transferIotaVC M k r)ᴴ * transferIotaVC M k r = (transferIotaJC M k r)ᴴ * transferIotaJC M k r := by
    rw [transferIotaVC, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ambEmbed_iotaJC]
  rw [h1, transferIotaJ_eqC, conjTranspose_mul, transferProj_selfAdjointC, Matrix.mul_assoc,
    ← Matrix.mul_assoc (transferIotaC M k r)ᴴ, iota_isometryC, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    transferProj_idemC]

theorem iotaV_projC (k : ℕ) (r : Fin k) : transferIotaVC M k r * transferProjC M k r = transferIotaVC M k r := by
  rw [transferIotaVC, Matrix.mul_assoc, iotaJ_projC]

theorem rangeProj_mul_iotaVC (k : ℕ) (r : Fin k) :
    transferRangeProjC M k r * transferIotaVC M k r = transferIotaVC M k r := by
  have hk := transferScale_ne_zeroC (pair := pair) (q := q)
  have e : ((q : ℂ) * (pair.leftSupport.card : ℂ)⁻¹) = (transferScaleC (pair := pair) (q := q))⁻¹ := by
    rw [transferScaleC, mul_inv, inv_inv, mul_comm]
  rw [transferRangeProjC, e, Matrix.smul_mul, Matrix.mul_assoc, iotaV_isometryC, Matrix.mul_smul, iotaV_projC,
    smul_smul, ← mul_pow, inv_mul_cancel₀ hk, one_pow, one_smul]

/-- **`Q_ι = n_R² ι ι^*` is an orthogonal projection.** -/
theorem rangeProj_isOrthProjectionC (k : ℕ) (r : Fin k) : IsOrthProjection (transferRangeProjC M k r) := by
  refine ⟨?_, ?_⟩
  · nth_rewrite 2 [transferRangeProjC]
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, rangeProj_mul_iotaVC]
    rfl
  · rw [transferRangeProjC, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    congr 1
    simp [star_pow, star_mul', Complex.conj_natCast]

/-- **`Q_ι` fixes the anchor `p ⊗ Ω ⊗ Ω`.** -/
theorem rangeProj_fixesC (k : ℕ) (r : Fin k) :
    transferRangeProjC M k r *ᵥ transferAnchorC M k r = transferAnchorC M k r := by
  rw [← iotaV_onesC, Matrix.mulVec_mulVec, rangeProj_mul_iotaVC]

/-! ### The range step -/

local instance vCoordDecEqC (k : ℕ) : DecidableEq (VCoordC M k) :=
  inferInstanceAs (DecidableEq ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) ×
    (pair.leftSupport × ((pair.leftSupport × Fin q) × pair.leftSupport))))

theorem exchange_isPassageC {T : Type} [Fintype T] [DecidableEq T] :
    SymPlGH.Paper.StepsDualYB.IsPassage (coordinateCodeExchange (D := pair.leftSupport) (X := T)) := by
  refine (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2 ⟨?_, ?_, ?_, ?_⟩
  · intro a x; rw [coordinateCodeExchange_block]; split_ifs <;> simp [Matrix.IsHermitian]
  · intro a x; rw [coordinateCodeExchange_block]; split_ifs <;> simp [IsIdempotentElem]
  · intro a; simp only [coordinateCodeExchange_block]; simp
  · intro x; simp only [coordinateCodeExchange_block]; simp

theorem hostZPass_unitaryC : (hostZPassR M)ᴴ * hostZPassR M = 1 ∧ hostZPassR M * (hostZPassR M)ᴴ = 1 :=
  ⟨(host_algebraR M 1 0).2.2.2.1, passage_coiso (host_algebraR M 1 0).2.2.2.1⟩

theorem transferAmbPass_eqC (k : ℕ) : transferAmbPassC M k =
    successiveCarrierPassage (coordinateCodeExchange (D := pair.leftSupport)
      (X := (outerCodeFamily _ _ M.hL M.hR).Tup (listL k)))
      (successiveCarrierPassage (mate (cornerPassC M)) (successiveCarrierPassage (hostZPassR M) (cornerPassC M))) := rfl

/-- **`c_𝒱` is unitary.** -/
theorem transferAmbPass_unitaryC (k : ℕ) :
    (transferAmbPassC M k)ᴴ * transferAmbPassC M k = 1 ∧ transferAmbPassC M k * (transferAmbPassC M k)ᴴ = 1 := by
  have hc := cornerPass_isPassageC M
  have hm := SymPlGH.Paper.StepsDualYB.mate_isPassage hc
  have hx := exchange_isPassageC (pair := pair) (T := (outerCodeFamily _ _ M.hL M.hR).Tup (listL k))
  have hz := hostZPass_unitaryC M
  have h1 := successiveCarrierPassage_unitary _ _ hz.1 hz.2 hc.1 hc.2.1
  have h2 := successiveCarrierPassage_unitary _ _ hm.1 hm.2.1 h1.1 h1.2
  rw [transferAmbPass_eqC]
  exact successiveCarrierPassage_unitary _ _ hx.1 hx.2.1 h2.1 h2.2

/-- **`c_𝒱` carries the vector `𝟙` of the fine classes of rows across.** -/
theorem transferAmbPass_rowUnitC (k : ℕ) : RowUnit (transferAmbPassC M k) := by
  have hc := cornerPass_isPassageC M
  have hm := SymPlGH.Paper.StepsDualYB.mate_isPassage hc
  have hx := exchange_isPassageC (pair := pair) (T := (outerCodeFamily _ _ M.hL M.hR).Tup (listL k))
  have hσ : RowUnit (fineSelfR M) := rowUnit_of_unit M.shostLawsR.r_unit
  have hS : RowUnit (transitS charts.left charts.leftForm M.hadamard.transpose) := rowUnit_of_unit M.shostLawsR.s_unit
  rw [transferAmbPass_eqC, show hostZPassR M = sideHostPass M.rightSide from rfl, sideHostPass_eq_successive M.rightSide]
  exact RowUnit.successive hx.2.2.2 (RowUnit.successive hm.2.2.2
    (RowUnit.successive (RowUnit.successive hσ hS) hc.2.2.2))

theorem chartV_twoCups_applyC (s1 s4 : pair.leftSupport) (w : pair.leftSupport × Fin q) :
    (cornerChartVC (charts := charts) *ᵥ twoCupsSC (pair := pair)) (s1, (w, s4)) =
      star (cornerSourceKR charts (s1, s4) w) := by
  simp only [cornerChartVC, twoCupsSC, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, ite_and, mul_ite, ite_mul, one_mul, zero_mul, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem transferAnchor_ne_zeroC (k : ℕ) (r : Fin k) : transferAnchorC M k r ≠ 0 := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty pair.leftSupport)
  have hK : cornerSourceKR charts * (cornerSourceKR charts)ᴴ = 1 := cornerSourceKR_coisometry M
  obtain ⟨w, hw⟩ : ∃ w, cornerSourceKR charts (s0, s0) w ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have e := congrArg (fun A : Matrix (pair.leftSupport × pair.leftSupport) _ ℂ => A (s0, s0) (s0, s0)) hK
    simp [Matrix.mul_apply, hcon] at e
  intro h0
  have e := congrFun h0 ((fun _ => refCC M), (s0, (w, s0)))
  simp only [transferAnchorC, Evaluation.Frames.tensorVec, chartV_twoCups_applyC, Pi.zero_apply, placeOne, listGamma,
    slotPoint, if_true, one_mul] at e
  exact hw (star_eq_zero.mp e)

/-- **Lemma 15.36, the range step**: the passage `c_𝒱` of the fine classes of rows through `𝒱` commutes with the
projection `Q_ι` onto the range of `ι`, `c_𝒱 (1 ⊗ Q_ι) = (Q_ι ⊗ 1) c_𝒱`. It is Lemma 13.3 with the transparent
anchor `p ⊗ Ω ⊗ Ω` and the second anchor `𝟙`; its finite-type input is that the powers of the transported
projection lie on finitely many lines. -/
theorem transfer_range_stepC (k : ℕ) (r : Fin k)
    (finite : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r))) :
    CommutesPass (transferAmbPassC M k) (transferAmbPassC M k) (transferRangeProjC M k r) := by
  have hu := transferAmbPass_unitaryC M k
  have T : RangeTransport (transferAmbPassC M k) (transferAnchorC M k r) (transferAnchorC M k r)
      (transferRangeProjC M k r) :=
    ⟨hu.1, hu.2, fun x => (transferAnchor_transparentC M k r).anchor x, rangeProj_isOrthProjectionC M k r,
      rangeProj_fixesC M k r⟩
  have hη := transferAnchor_ne_zeroC M k r
  have hξ : (fun _ => (1 : ℂ) : pair.leftSupport → ℂ) ≠ 0 := by
    obtain ⟨s0⟩ := (inferInstance : Nonempty pair.leftSupport)
    intro h; have := congrFun h s0; simp at this
  have hP := T.projection_eq_of_anchor hη finite hξ (fun a => (transferAmbPass_rowUnitC M k).carries a)
  have hR := T.range_eq_kronecker hη finite
  rw [hP] at hR
  unfold transportedRange at hR
  unfold CommutesPass
  calc transferAmbPassC M k * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ transferRangeProjC M k r)
      = transferAmbPassC M k * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ transferRangeProjC M k r) *
          ((transferAmbPassC M k)ᴴ * transferAmbPassC M k) := by rw [hu.1, Matrix.mul_one]
    _ = (transferRangeProjC M k r ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * transferAmbPassC M k := by
        rw [← Matrix.mul_assoc, hR]

/-! ### The passage through the transfer wire -/

theorem transferScale_inv_sqC :
    ((q : ℂ) * (pair.leftSupport.card : ℂ)⁻¹) ^ 2 = ((transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹ := by
  rw [transferScaleC, ← inv_pow, mul_inv, inv_inv, mul_comm]

theorem star_transferScale_inv_sqC :
    star (((transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹) = ((transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹ := by
  simp [transferScaleC, star_pow]

/-- The unscaled compression `(ι^* ⊗ 1) c_𝒱 (1 ⊗ ι)`. -/
abbrev transferCompressC (k : ℕ) (r : Fin k) :
    Matrix (((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) × pair.leftSupport)
      (pair.leftSupport × ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q))) ℂ :=
  ((transferIotaVC M k r)ᴴ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * transferAmbPassC M k *
    ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ transferIotaVC M k r)

theorem transferPass_eqC (k : ℕ) (r : Fin k) :
    transferPassC M k r = ((transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹ • transferCompressC M k r := by
  rw [transferPassC, transferScale_inv_sqC]

theorem rangeProj_eqC (k : ℕ) (r : Fin k) :
    transferIotaVC M k r * (transferIotaVC M k r)ᴴ = (transferScaleC (pair := pair) (q := q)) ^ 2 • transferRangeProjC M k r := by
  have hk2 : (transferScaleC (pair := pair) (q := q)) ^ 2 ≠ 0 := pow_ne_zero 2 (transferScale_ne_zeroC (pair := pair) (q := q))
  rw [transferRangeProjC, transferScale_inv_sqC, smul_smul, mul_inv_cancel₀ hk2, one_smul]

theorem iotaV_conj_rangeProjC (k : ℕ) (r : Fin k) :
    (transferIotaVC M k r)ᴴ * transferRangeProjC M k r = (transferIotaVC M k r)ᴴ := by
  have h := congrArg conjTranspose (rangeProj_mul_iotaVC M k r)
  rwa [conjTranspose_mul, (rangeProj_isOrthProjectionC M k r).hermitian] at h

/-- **`ι` commutes with the passages** (Lemma 15.36): `c_𝒱 (1 ⊗ ι) = (ι ⊗ 1) c_𝒥`. -/
theorem iota_commutesPassC (k : ℕ) (r : Fin k)
    (finite : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r))) :
    CommutesPass (transferPassC M k r) (transferAmbPassC M k) (transferIotaVC M k r) := by
  have hR := transfer_range_stepC M k r finite
  have hk2 : (transferScaleC (pair := pair) (q := q)) ^ 2 ≠ 0 := pow_ne_zero 2 (transferScale_ne_zeroC (pair := pair) (q := q))
  unfold CommutesPass at hR ⊢
  have e1 : (transferIotaVC M k r ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * transferCompressC M k r =
      ((transferIotaVC M k r * (transferIotaVC M k r)ᴴ) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        transferAmbPassC M k * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ transferIotaVC M k r) := by
    simp only [transferCompressC, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  symm
  rw [transferPass_eqC, Matrix.mul_smul, e1, rangeProj_eqC, smul_kronecker, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hk2, one_smul, ← hR, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    rangeProj_mul_iotaVC]

/-- **`c_𝒥` is a passage through `𝒥`** (Lemma 15.36): `c_𝒥^* c_𝒥 = 1 ⊗ l(p) r(p)` and
`c_𝒥 c_𝒥^* = l(p) r(p) ⊗ 1`. -/
theorem transferPass_lawsC (k : ℕ) (r : Fin k)
    (finite : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r))) :
    (transferPassC M k r)ᴴ * transferPassC M k r =
        (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ transferProjC M k r ∧
      transferPassC M k r * (transferPassC M k r)ᴴ =
        transferProjC M k r ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ) := by
  have hR := transfer_range_stepC M k r finite
  have hu := transferAmbPass_unitaryC M k
  have hk2 : (transferScaleC (pair := pair) (q := q)) ^ 2 ≠ 0 := pow_ne_zero 2 (transferScale_ne_zeroC (pair := pair) (q := q))
  unfold CommutesPass at hR
  set ι := transferIotaVC M k r
  set c := transferAmbPassC M k
  set Q := transferRangeProjC M k r
  set κ2 := (transferScaleC (pair := pair) (q := q)) ^ 2
  have hR1 : cᴴ * (Q ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * c =
      (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ Q := by
    rw [Matrix.mul_assoc, ← hR, ← Matrix.mul_assoc, hu.1, Matrix.one_mul]
  have hR2 : c * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ Q) * cᴴ =
      Q ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ) := by
    rw [hR, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  have hιι : ιᴴ * ι = κ2 • transferProjC M k r := iotaV_isometryC M k r
  have hQ : ι * ιᴴ = κ2 • Q := rangeProj_eqC M k r
  have hιQι : ιᴴ * Q * ι = κ2 • transferProjC M k r := by rw [iotaV_conj_rangeProjC, hιι]
  constructor
  · have e : (transferCompressC M k r)ᴴ * transferCompressC M k r =
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ ιᴴ) * (cᴴ * ((ι * ιᴴ) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * c) * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ ι) := by
      rw [show (ι * ιᴴ) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ) = (ι ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * (ιᴴ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) by simp only [← mul_kronecker_mul, Matrix.mul_one]]
      simp only [transferCompressC, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
      all_goals rfl
    rw [transferPass_eqC, conjTranspose_smul, star_transferScale_inv_sqC, Matrix.smul_mul, Matrix.mul_smul, e, hQ,
      smul_kronecker]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hR1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hιQι, kronecker_smul,
      smul_smul, smul_smul, smul_smul]
    have hs : ((transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹ * ((transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹ *
        κ2 * κ2 = 1 := by
      calc _ = (κ2⁻¹ * κ2) * (κ2⁻¹ * κ2) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hk2, one_mul]
    rw [hs, one_smul]
  · have e : transferCompressC M k r * (transferCompressC M k r)ᴴ =
        (ιᴴ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * (c * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (ι * ιᴴ)) * cᴴ) * (ι ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) := by
      rw [show (1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (ι * ιᴴ) = ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ ι) * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ ιᴴ) by simp only [← mul_kronecker_mul, Matrix.mul_one]]
      simp only [transferCompressC, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
      all_goals rfl
    rw [transferPass_eqC, conjTranspose_smul, star_transferScale_inv_sqC, Matrix.smul_mul, Matrix.mul_smul, e, hQ,
      kronecker_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hR2, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, hιQι, smul_kronecker,
      smul_smul, smul_smul, smul_smul]
    have hs : ((transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹ * ((transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹ *
        κ2 * κ2 = 1 := by
      calc _ = (κ2⁻¹ * κ2) * (κ2⁻¹ * κ2) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hk2, one_mul]
    rw [hs, one_smul]

/-- **The seed `w̃_𝒥 = l(p) r(p) (𝟙 ⊗ 𝟙 ⊗ 𝟙)` is transparent for `c_𝒥`** (Lemma 15.36). -/
theorem transferSeed_transparentC (k : ℕ) (r : Fin k) :
    Transparent (transferPassC M k r) (transferProjC M k r *ᵥ fun _ => 1) := by
  have hk2 : (transferScaleC (pair := pair) (q := q)) ^ 2 ≠ 0 := pow_ne_zero 2 (transferScale_ne_zeroC (pair := pair) (q := q))
  have hA := transferAnchor_transparentC M k r
  have h1 : transferIotaVC M k r *ᵥ (transferProjC M k r *ᵥ fun _ => 1) = transferAnchorC M k r := by
    rw [Matrix.mulVec_mulVec, iotaV_projC, iotaV_onesC]
  have h2 : (transferIotaVC M k r)ᴴ *ᵥ transferAnchorC M k r =
      (transferScaleC (pair := pair) (q := q)) ^ 2 • (transferProjC M k r *ᵥ fun _ => 1) := by
    rw [← iotaV_onesC, Matrix.mulVec_mulVec, iotaV_isometryC, Matrix.smul_mulVec]
  refine transparent_of_anchor fun x => ?_
  rw [transferPass_eqC, Matrix.smul_mulVec, transferCompressC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec, h1, hA.anchor, kronecker_mulVec_tensorVec', Matrix.one_mulVec, h2]
  funext p
  simp only [Pi.smul_apply, Evaluation.Frames.tensorVec, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hk2, one_mul]

end Corner

end SymPlGH.Paper.Section15Steps
