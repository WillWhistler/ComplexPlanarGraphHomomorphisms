module

public import SymPlGH.Paper.Section15StepsBundlesProductTau
public import SymPlGH.Paper.Section15StepsBundlesPairEqualCross
public import SymPlGH.Paper.Section15StepsBundlesThreeYB

/-!
# Section 15.11, Lemma 15.58: the passage of the bundle of `X ⊗ Y` through a bundle `Z̲`, factor by factor

The passage of a bundle `D̲` through a bundle `Z̲` is read through `z = c ρ_Z : Z̲ → T_Z ⊗ 𝒪` as the passage of `D̲`
through the string `T_Z` followed by its passage through the two coarse numbers: `(z ⊗ 1) R̲_{D,Z} = H_D (1 ⊗ z)`,
`H_D = (1 ⊗ τ_D^*)(R̲_{D,T_Z} ⊗ 1)` (Lemma 15.57). For the bundle of `X ⊗ Y`, identified with `X^♮ ⊗_𝒪 Y^♮` by `U`, the
passages through `T_Z` and through the coarse numbers are made factor by factor; so is `H`, the only interchange being
that of the passage of `X̲` through `T_Z` with that of `Y̲` through `𝒪`; and since `z^* z = ν_Z`,

  `(1_Z ⊗ U) R̲_{X⊗Y,Z} = (R̲_{X,Z} ⊗ 1_Y)(1_X ⊗ R̲_{Y,Z}) (U ⊗ 1_Z)`.

* `throughTwo`: the passage of a wire through `T` and then through `O`, a passage through `T ⊗ O`;
* `passageBlock_throughTwo`, `passageBlock_successivePass`: their blocks;
* `throughTwo_product`: a passage of a product through `T` and one through `O`, both made factor by factor, give one
  through `T ⊗ O` made factor by factor;
* `successivePass_natural`: the successive passage is natural in the wire passed;
* `bundleCompressH_eq`;
* `bundleCross_juxt`: **the passage of the bundle of `X ⊗ Y` through a bundle**;
* `bundleCross_juxt_balance`: it carries `π_= ⊗ 1` to `1 ⊗ π_=`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Algebra

variable {T O X Y W Z Zl : Type} [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Fintype Zl] [DecidableEq Zl]

/-- **The passage of a wire `X` through `T` and then through `O`**, a passage through `T ⊗ O`. -/
def throughTwo (cT : Matrix (T × X) (X × T) ℂ) (cO : Matrix (O × X) (X × O) ℂ) :
    Matrix ((T × O) × X) (X × (T × O)) ℂ :=
  (((1 : Matrix T T ℂ) ⊗ₖ cO) * (cT ⊗ₖ (1 : Matrix O O ℂ)).submatrix (Equiv.prodAssoc T X O).symm
    (Equiv.prodAssoc X T O).symm).submatrix (Equiv.prodAssoc T O X) id

theorem passageBlock_throughTwo (cT : Matrix (T × X) (X × T) ℂ) (cO : Matrix (O × X) (X × O) ℂ) (x x' : X) :
    passageBlock (throughTwo cT cO) x x' = ∑ m, passageBlock cT m x' ⊗ₖ passageBlock cO x m := by
  ext ⟨t, o⟩ ⟨t', o'⟩
  simp only [throughTwo, passageBlock, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem passageBlock_successivePass (cX : Matrix (Z × X) (X × Z) ℂ) (cY : Matrix (Z × Y) (Y × Z) ℂ) (x x' : X)
    (y y' : Y) :
    passageBlock (successivePass cX cY) (x, y) (x', y') = passageBlock cX x x' * passageBlock cY y y' := by
  rw [successivePass_eq_cable]
  rfl

theorem passageBlock_successivePass' (cX : Matrix (Z × X) (X × Z) ℂ) (cY : Matrix (Z × Y) (Y × Z) ℂ) (x : X) (y : Y)
    (q : X × Y) :
    passageBlock (successivePass cX cY) (x, y) q = passageBlock cX x q.1 * passageBlock cY y q.2 :=
  passageBlock_successivePass cX cY x q.1 y q.2

/-- The product law of a passage, read on the blocks. -/
theorem product_blocks {cP : Matrix (Z × W) (W × Z) ℂ} {cX : Matrix (Z × X) (X × Z) ℂ} {cY : Matrix (Z × Y) (Y × Z) ℂ}
    {U : Matrix (X × Y) W ℂ}
    (h : ((1 : Matrix Z Z ℂ) ⊗ₖ U) * cP = successivePass cX cY * (U ⊗ₖ (1 : Matrix Z Z ℂ))) (x : X) (y : Y)
    (p : W) :
    ∑ q : X × Y, U q p • (passageBlock cX x q.1 * passageBlock cY y q.2) =
      ∑ a, U (x, y) a • passageBlock cP a p := by
  have k := (natural_iff_blocks (successivePass cX cY) cP U).1 h.symm (x, y) p
  rw [← k]
  exact Finset.sum_congr rfl fun q _ => by rw [passageBlock_successivePass']

/-- **A passage of a product through `T` and one through `O`, both made factor by factor, give one through `T ⊗ O`
made factor by factor.** -/
theorem throughTwo_product {pP : Matrix (T × W) (W × T) ℂ} {pX : Matrix (T × X) (X × T) ℂ}
    {pY : Matrix (T × Y) (Y × T) ℂ} {tP : Matrix (O × W) (W × O) ℂ} {tX : Matrix (O × X) (X × O) ℂ}
    {tY : Matrix (O × Y) (Y × O) ℂ} {U : Matrix (X × Y) W ℂ}
    (hT : ((1 : Matrix T T ℂ) ⊗ₖ U) * pP = successivePass pX pY * (U ⊗ₖ (1 : Matrix T T ℂ)))
    (hO : ((1 : Matrix O O ℂ) ⊗ₖ U) * tP = successivePass tX tY * (U ⊗ₖ (1 : Matrix O O ℂ))) :
    ((1 : Matrix (T × O) (T × O) ℂ) ⊗ₖ U) * throughTwo pP tP =
      successivePass (throughTwo pX tX) (throughTwo pY tY) * (U ⊗ₖ (1 : Matrix (T × O) (T × O) ℂ)) := by
  refine ((natural_iff_blocks (successivePass (throughTwo pX tX) (throughTwo pY tY)) (throughTwo pP tP) U).2
    ?_).symm
  rintro ⟨x, y⟩ p
  have eT := fun (q : X × Y) => product_blocks hT q.1 q.2 p
  have eO := fun (m : W) => product_blocks hO x y m
  simp only [passageBlock_successivePass', passageBlock_throughTwo]
  calc ∑ q : X × Y, U q p • ((∑ m, passageBlock pX m q.1 ⊗ₖ passageBlock tX x m) *
          ∑ m, passageBlock pY m q.2 ⊗ₖ passageBlock tY y m)
      = ∑ q : X × Y, U q p • ∑ r : X × Y, (passageBlock pX r.1 q.1 * passageBlock pY r.2 q.2) ⊗ₖ
          (passageBlock tX x r.1 * passageBlock tY y r.2) := by
        apply Finset.sum_congr rfl
        intro q _
        congr 1
        rw [Finset.sum_mul, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro m₁ _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m₂ _ => by rw [← Matrix.mul_kronecker_mul]
    _ = ∑ r : X × Y, (∑ q : X × Y, U q p • (passageBlock pX r.1 q.1 * passageBlock pY r.2 q.2)) ⊗ₖ
          (passageBlock tX x r.1 * passageBlock tY y r.2) := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← sum_kron_const]
        exact Finset.sum_congr rfl fun q _ => by rw [Matrix.smul_kronecker]
    _ = ∑ r : X × Y, (∑ m, U r m • passageBlock pP m p) ⊗ₖ (passageBlock tX x r.1 * passageBlock tY y r.2) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [eT r]
    _ = ∑ m, passageBlock pP m p ⊗ₖ ∑ r : X × Y, U r m • (passageBlock tX x r.1 * passageBlock tY y r.2) := by
        simp only [← sum_kron_const, ← const_kron_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => by
          rw [Matrix.smul_kronecker, Matrix.kronecker_smul]
    _ = ∑ m, passageBlock pP m p ⊗ₖ ∑ a, U (x, y) a • passageBlock tP a m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [eO m]
    _ = ∑ a, U (x, y) a • ∑ m, passageBlock pP m p ⊗ₖ passageBlock tP a m := by
        simp only [← const_kron_sum, Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by rw [Matrix.kronecker_smul]

theorem kron_one_mul_apply' {A A' : Type} [Fintype A'] (z : Matrix A A' ℂ) (Cm : Matrix (A' × X) (X × Zl) ℂ)
    (a : A) (x x' : X) (b : Zl) :
    ((z ⊗ₖ (1 : Matrix X X ℂ)) * Cm) (a, x) (x', b) = ∑ c, z a c * Cm (c, x) (x', b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hy])
    (by simp)]
  simp [Matrix.kroneckerMap_apply]

theorem mul_one_kron_apply' {A A' : Type} [Fintype A] (Hm : Matrix (Z × X) (X × A) ℂ) (z : Matrix A A' ℂ)
    (a : Z) (x x' : X) (b : A') :
    (Hm * ((1 : Matrix X X ℂ) ⊗ₖ z)) (a, x) (x', b) = ∑ c, Hm (a, x) (x', c) * z c b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x' (fun y _ hy => Finset.sum_eq_zero fun c _ => by
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hy]) (by simp)]
  simp [Matrix.kroneckerMap_apply]

theorem successivePass_apply (cX : Matrix (Z × X) (X × Z) ℂ) (cY : Matrix (Z × Y) (Y × Z) ℂ) (a : Z) (x x' : X)
    (y y' : Y) (b : Z) :
    successivePass cX cY (a, (x, y)) ((x', y'), b) = ∑ w, cX (a, x) (x', w) * cY (w, y) (y', b) := by
  rw [successivePass_eq_cable]
  rfl

/-- **The successive passage is natural in the wire passed**: if `z` carries `C_X`, `C_Y` to `H_X`, `H_Y`, it carries
`(C_X ⊗ 1)(1 ⊗ C_Y)` to `(H_X ⊗ 1)(1 ⊗ H_Y)`. -/
theorem successivePass_natural (z : Matrix Z Zl ℂ) {CX : Matrix (Zl × X) (X × Zl) ℂ} {CY : Matrix (Zl × Y) (Y × Zl) ℂ}
    {HX : Matrix (Z × X) (X × Z) ℂ} {HY : Matrix (Z × Y) (Y × Z) ℂ}
    (hX : (z ⊗ₖ (1 : Matrix X X ℂ)) * CX = HX * ((1 : Matrix X X ℂ) ⊗ₖ z))
    (hY : (z ⊗ₖ (1 : Matrix Y Y ℂ)) * CY = HY * ((1 : Matrix Y Y ℂ) ⊗ₖ z)) :
    (z ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) * successivePass CX CY =
      successivePass HX HY * ((1 : Matrix (X × Y) (X × Y) ℂ) ⊗ₖ z) := by
  have eX : ∀ a x x' w, ∑ c, z a c * CX (c, x) (x', w) = ∑ c, HX (a, x) (x', c) * z c w := fun a x x' w => by
    have k := congrFun (congrFun hX (a, x)) (x', w)
    rwa [kron_one_mul_apply', mul_one_kron_apply'] at k
  have eY : ∀ a y y' w, ∑ c, z a c * CY (c, y) (y', w) = ∑ c, HY (a, y) (y', c) * z c w := fun a y y' w => by
    have k := congrFun (congrFun hY (a, y)) (y', w)
    rwa [kron_one_mul_apply', mul_one_kron_apply'] at k
  ext ⟨a, x, y⟩ ⟨⟨x', y'⟩, b⟩
  rw [kron_one_mul_apply', mul_one_kron_apply']
  simp only [successivePass_apply]
  calc ∑ c, z a c * ∑ w, CX (c, x) (x', w) * CY (w, y) (y', b)
      = ∑ w, (∑ c, z a c * CX (c, x) (x', w)) * CY (w, y) (y', b) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ w, (∑ c, HX (a, x) (x', c) * z c w) * CY (w, y) (y', b) := by simp only [eX]
    _ = ∑ c, HX (a, x) (x', c) * ∑ w, z c w * CY (w, y) (y', b) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ c, HX (a, x) (x', c) * ∑ w, HY (c, y) (y', w) * z w b := by simp only [eY]
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Algebra

section Bundles

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B B' Bz : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc)

/-- The passage of a bundle through a string and then through the coarse numbers is `throughTwo`. -/
theorem bundleCompressH_eq (T : List Bool) :
    bundleCompressH M xfer roots conj keep positive d B T =
      throughTwo (bundlePassB M xfer roots conj keep positive d B T)
        (bundleTauPair M xfer roots conj keep positive d B)ᴴ := rfl

/-- **Lemma 15.58, the passage of the bundle of `X ⊗ Y` through a bundle `Z̲` is made factor by factor**:
`(1_Z ⊗ U) R̲_{X⊗Y,Z} = (R̲_{X,Z} ⊗ 1_Y)(1_X ⊗ R̲_{Y,Z}) (U ⊗ 1_Z)`, for the identification `U` of rule (L2). -/
theorem bundleCross_juxt (lxfer : LocalToFine D period M.X hl hr) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ U) * bundleCross M xfer roots conj keep positive d (B.juxt B') Bz =
      successivePass (bundleCross M xfer roots conj keep positive d B Bz)
          (bundleCross M xfer roots conj keep positive d B' Bz) *
        (U ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) := by
  set T := realPow (wordLen Bz.X.word) with hT
  set z := bundleRealPass M xfer roots conj keep positive d Bz with hz
  have hc := fun (Bx : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) => bundleCross_compress M xfer roots conj keep positive d Bx Bz lxfer
  have hH : ((1 : Matrix (strType q T × (shoreFamily M).Tup bundleSort)
        (strType q T × (shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ U) *
        bundleCompressH M xfer roots conj keep positive d (B.juxt B') T =
      successivePass (bundleCompressH M xfer roots conj keep positive d B T)
          (bundleCompressH M xfer roots conj keep positive d B' T) *
        (U ⊗ₖ (1 : Matrix (strType q T × (shoreFamily M).Tup bundleSort)
          (strType q T × (shoreFamily M).Tup bundleSort) ℂ)) := by
    rw [bundleCompressH_eq, bundleCompressH_eq, bundleCompressH_eq]
    exact throughTwo_product (bundlePassB_juxt M xfer roots conj keep positive d B B' hU T)
      (bundleTau_juxt_adj M xfer roots conj keep positive d B B' hU)
  have hnat := successivePass_natural z (hc B) (hc B')
  have hν : ((placeScale pair Bz.X.word : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc Bz.X Bz.i Bz.hi Bz.hii).1.1.ne'
  refine kron_left_cancel z hν (bundleRealPass_gram M xfer roots conj keep positive d Bz) ?_
  have k1 : (z ⊗ₖ (1 : Matrix (B.L × B'.L) (B.L × B'.L) ℂ)) * ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ U) =
      ((1 : Matrix (strType q T × (shoreFamily M).Tup bundleSort)
        (strType q T × (shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ U) *
        (z ⊗ₖ (1 : Matrix (B.juxt B').L (B.juxt B').L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  have k2 : (U ⊗ₖ (1 : Matrix (strType q T × (shoreFamily M).Tup bundleSort)
        (strType q T × (shoreFamily M).Tup bundleSort) ℂ)) * ((1 : Matrix (B.juxt B').L (B.juxt B').L ℂ) ⊗ₖ z) =
      ((1 : Matrix (B.L × B'.L) (B.L × B'.L) ℂ) ⊗ₖ z) * (U ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
  calc (z ⊗ₖ (1 : Matrix (B.L × B'.L) (B.L × B'.L) ℂ)) *
        (((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ U) * bundleCross M xfer roots conj keep positive d (B.juxt B') Bz)
      = ((1 : Matrix (strType q T × (shoreFamily M).Tup bundleSort)
          (strType q T × (shoreFamily M).Tup bundleSort) ℂ) ⊗ₖ U) *
          ((z ⊗ₖ (1 : Matrix (B.juxt B').L (B.juxt B').L ℂ)) *
            bundleCross M xfer roots conj keep positive d (B.juxt B') Bz) := by
        rw [← Matrix.mul_assoc, k1, Matrix.mul_assoc]
    _ = successivePass (bundleCompressH M xfer roots conj keep positive d B T)
          (bundleCompressH M xfer roots conj keep positive d B' T) *
          ((U ⊗ₖ (1 : Matrix (strType q T × (shoreFamily M).Tup bundleSort)
            (strType q T × (shoreFamily M).Tup bundleSort) ℂ)) * ((1 : Matrix (B.juxt B').L (B.juxt B').L ℂ) ⊗ₖ z)) := by
        rw [hc (B.juxt B'), ← Matrix.mul_assoc, hH, Matrix.mul_assoc]
    _ = (z ⊗ₖ (1 : Matrix (B.L × B'.L) (B.L × B'.L) ℂ)) *
          (successivePass (bundleCross M xfer roots conj keep positive d B Bz)
            (bundleCross M xfer roots conj keep positive d B' Bz) * (U ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ))) := by
        rw [k2, ← Matrix.mul_assoc, ← hnat, Matrix.mul_assoc]

/-- **The passage of the bundle of `X ⊗ Y` through `Z̲` carries `π_= ⊗ 1` to `1 ⊗ π_=`**, `π_= = U U^*` the part of
`X̲ ⊗ Y̲` where the two pairs of labels are equal. -/
theorem bundleCross_juxt_balance (lxfer : LocalToFine D period M.X hl hr) {U : Matrix (B.L × B'.L) (B.juxt B').L ℂ}
    (hU : IsProductLift B.base B'.base (B.juxt B').base (1 : Matrix (B.X.Xo × B'.X.Xo) (B.X.Xo × B'.X.Xo) ℂ) U) :
    successivePass (bundleCross M xfer roots conj keep positive d B Bz)
        (bundleCross M xfer roots conj keep positive d B' Bz) * ((U * Uᴴ) ⊗ₖ (1 : Matrix Bz.L Bz.L ℂ)) =
      ((1 : Matrix Bz.L Bz.L ℂ) ⊗ₖ (U * Uᴴ)) *
        successivePass (bundleCross M xfer roots conj keep positive d B Bz)
          (bundleCross M xfer roots conj keep positive d B' Bz) :=
  successivePass_balance (bundleCross_juxt M xfer roots conj keep positive d B B' Bz lxfer hU)
    (Corner.bundleCross_unitary M xfer roots conj keep positive d (B.juxt B') Bz lxfer).2
    (successivePass_adj_mul (Corner.bundleCross_unitary M xfer roots conj keep positive d B Bz lxfer).1
      (Corner.bundleCross_unitary M xfer roots conj keep positive d B' Bz lxfer).1)

end Bundles

end SymPlGH.Paper.Section15Steps
