module

public import SymPlGH.Paper.Section15StepsBundlesFreeLists

/-!
# Section 15.11, Lemma 15.57: the Yang–Baxter relation of three passages from their compressions

Let `c_{X,Y}` satisfy the Yang–Baxter relation with the passages `R_X`, `R_Y` of `X`, `Y` through a string `T` and with
unitary passages `τ_X`, `τ_Y` of a wire `O` through them, and let `c_{X,Z}`, `c_{Y,Z}` be read through a map
`z : Z → T ⊗ O` with `z^* z = ν 1`, `ν ≠ 0`, as the passage through `T` followed by the inverse passage of `O`:
`(1 ⊗ τ_X)(z ⊗ 1) c_{X,Z} = (R_X ⊗ 1)(1 ⊗ z)`. Then `c_{X,Y}`, `c_{X,Z}` and `c_{Y,Z}` satisfy the Yang–Baxter relation:
both sides, read through `z` and the passages of `O`, are the same passage through `T`, and `z`, `τ_X`, `τ_Y` are
cancelled by their adjoints.

* `vec_eq_of_gram`: a vector is determined by its image under a nonzero multiple of an isometry;
* `yb_of_compressions`: the Yang–Baxter relation of the three passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open Matrix
open scoped Matrix Kronecker

namespace SymPlGH.Paper.Section15Steps

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {X Y Zt T O : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Zt] [DecidableEq Zt]
  [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O]

/-- **A vector is determined by its image under a map with a nonzero multiple of an isometry**: if `A^* A = c 1`,
`c ≠ 0`, and `A v = A w`, then `v = w`. -/
theorem vec_eq_of_gram {I K : Type} [Fintype I] [Fintype K] [DecidableEq K] (A : Matrix I K ℂ) (c : ℂ) (hc : c ≠ 0)
    (hA : Aᴴ * A = c • 1) (v w : K → ℂ) (h : ∀ i, ∑ k, A i k * v k = ∑ k, A i k * w k) : v = w := by
  have h1 : A *ᵥ v = A *ᵥ w := funext fun i => by simp only [Matrix.mulVec, dotProduct]; exact h i
  have h2 := congrArg (fun u => Aᴴ *ᵥ u) h1
  simp only [Matrix.mulVec_mulVec, hA, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  exact smul_right_injective _ hc h2

/-- **The Yang–Baxter relation of three passages from their compressions** (proof of Lemma 15.57): let `R_X`, `R_Y` be
passages of `X`, `Y` through `T`, `τ_X`, `τ_Y` unitary passages of `O` through them, and `z : Z → T ⊗ O` with
`z^* z = ν 1`, `ν ≠ 0`. If `c_{X,Y}` satisfies the Yang–Baxter relation with `R_X`, `R_Y` and with `τ_X`, `τ_Y`, and
`c_{X,Z}`, `c_{Y,Z}` are read through `z` as `R` followed by `τ^*` — `(1 ⊗ τ)(z ⊗ 1) c_{X,Z} = (R_X ⊗ 1)(1 ⊗ z)` — then
`c_{X,Y}`, `c_{X,Z}`, `c_{Y,Z}` satisfy the Yang–Baxter relation. -/
theorem yb_of_compressions (cXY : Matrix (Y × X) (X × Y) ℂ) (cXZ : Matrix (Zt × X) (X × Zt) ℂ)
    (cYZ : Matrix (Zt × Y) (Y × Zt) ℂ) (RX : Matrix (T × X) (X × T) ℂ) (RY : Matrix (T × Y) (Y × T) ℂ)
    (τX : Matrix (X × O) (O × X) ℂ) (τY : Matrix (Y × O) (O × Y) ℂ) (z : Matrix (T × O) Zt ℂ) (ν : ℂ)
    (hX : ((1 : Matrix T T ℂ) ⊗ₖ τX) * (z ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc T O X).symm id * cXZ =
      (RX ⊗ₖ (1 : Matrix O O ℂ)).submatrix (Equiv.prodAssoc T X O).symm (Equiv.prodAssoc X T O).symm *
        ((1 : Matrix X X ℂ) ⊗ₖ z))
    (hY : ((1 : Matrix T T ℂ) ⊗ₖ τY) * (z ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T O Y).symm id * cYZ =
      (RY ⊗ₖ (1 : Matrix O O ℂ)).submatrix (Equiv.prodAssoc T Y O).symm (Equiv.prodAssoc Y T O).symm *
        ((1 : Matrix Y Y ℂ) ⊗ₖ z))
    (hT : (RY ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc T Y X).symm (Equiv.prodAssoc Y T X).symm *
        ((1 : Matrix Y Y ℂ) ⊗ₖ RX) * (cXY ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Equiv.prodAssoc Y X T).symm
          (Equiv.prodAssoc X Y T).symm =
      ((1 : Matrix T T ℂ) ⊗ₖ cXY) * (RX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc T X Y).symm
          (Equiv.prodAssoc X T Y).symm * ((1 : Matrix X X ℂ) ⊗ₖ RY))
    (hO : ((1 : Matrix Y Y ℂ) ⊗ₖ τX).submatrix (Equiv.prodAssoc Y X O) id *
        (τY ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Y O X).symm (Equiv.prodAssoc O Y X).symm *
        ((1 : Matrix O O ℂ) ⊗ₖ cXY) =
      (cXY ⊗ₖ (1 : Matrix O O ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ τY).submatrix (Equiv.prodAssoc X Y O) id *
        (τX ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc X O Y).symm (Equiv.prodAssoc O X Y).symm)
    (hτX : τXᴴ * τX = 1) (hτY : τYᴴ * τY = 1) (hz : zᴴ * z = ν • 1) (hν : ν ≠ 0) :
    (cYZ ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc Zt Y X).symm (Equiv.prodAssoc Y Zt X).symm *
        ((1 : Matrix Y Y ℂ) ⊗ₖ cXZ) * (cXY ⊗ₖ (1 : Matrix Zt Zt ℂ)).submatrix (Equiv.prodAssoc Y X Zt).symm
          (Equiv.prodAssoc X Y Zt).symm =
      ((1 : Matrix Zt Zt ℂ) ⊗ₖ cXY) * (cXZ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Zt X Y).symm
          (Equiv.prodAssoc X Zt Y).symm * ((1 : Matrix X X ℂ) ⊗ₖ cYZ) := by
  -- the four hypotheses entrywise
  have eX : ∀ t x' o x zz, (∑ z1, ∑ x1, (∑ o1, τX (x', o) (o1, x1) * z (t, o1) z1) * cXZ (z1, x1) (x, zz)) =
      ∑ t1, RX (t, x') (x, t1) * z (t1, o) zz := by
    intro t x' o x zz
    have e := congrFun (congrFun hX (t, (x', o))) (x, zz)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] using e
  have eY : ∀ t y' o y zz, (∑ z1, ∑ y1, (∑ o1, τY (y', o) (o1, y1) * z (t, o1) z1) * cYZ (z1, y1) (y, zz)) =
      ∑ t1, RY (t, y') (y, t1) * z (t1, o) zz := by
    intro t y' o y zz
    have e := congrFun (congrFun hY (t, (y', o))) (y, zz)
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] using e
  have eT : ∀ t y'' x'' x y t0, (∑ y', ∑ x', (∑ t1, RY (t, y'') (y', t1) * RX (t1, x'') (x', t0)) * cXY (y', x') (x, y)) =
      ∑ t1, ∑ y1, (∑ x2, cXY (y'', x'') (x2, y1) * RX (t, x2) (x, t1)) * RY (t1, y1) (y, t0) := by
    intro t y'' x'' x y t0
    have e := congrFun (congrFun hT (t, (y'', x''))) (x, (y, t0))
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] using e
  have eO : ∀ y2 x3 o3 o x y, (∑ y1, ∑ x1, (∑ o2, τX (x3, o3) (o2, x1) * τY (y2, o2) (o, y1)) * cXY (y1, x1) (x, y)) =
      ∑ x1, ∑ o1, (∑ y3, cXY (y2, x3) (x1, y3) * τY (y3, o3) (o1, y)) * τX (x1, o1) (o, x) := by
    intro y2 x3 o3 o x y
    have e := congrFun (congrFun hO ((y2, x3), o3)) (o, (x, y))
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero] using e
  ext ⟨a, b, c⟩ ⟨x, y, zz⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  -- the two sides as functions of the output
  set FLs : Zt → Y → X → ℂ := fun zz'' y'' x'' =>
    ∑ y', ∑ x', (∑ z', cYZ (zz'', y'') (y', z') * cXZ (z', x'') (x', zz)) * cXY (y', x') (x, y) with hFLs
  set FRs : Zt → Y → X → ℂ := fun zz'' y'' x'' =>
    ∑ z1, ∑ y1, (∑ x2, cXY (y'', x'') (x2, y1) * cXZ (zz'', x2) (x, z1)) * cYZ (z1, y1) (y, zz) with hFRs
  show FLs a b c = FRs a b c
  -- both sides read through `z`, `τ_Y` and `τ_X`
  set W : T → Y → X → O → ℂ := fun t y2 x3 o3 =>
    ∑ t2, z (t2, o3) zz * ∑ t1, ∑ y1, (∑ x2, cXY (y2, x3) (x2, y1) * RX (t, x2) (x, t1)) * RY (t1, y1) (y, t2) with hW
  have AL : ∀ t y2 x3 o3, (∑ o2, ∑ x'', τX (x3, o3) (o2, x'') * ∑ o, ∑ y'', τY (y2, o2) (o, y'') *
      ∑ zz'', z (t, o) zz'' * FLs zz'' y'' x'') = W t y2 x3 o3 := by
    intro t y2 x3 o3
    simp only [hFLs, hW]
    calc _ = ∑ o2, ∑ x'', ∑ y', ∑ x', ∑ z', τX (x3, o3) (o2, x'') * cXZ (z', x'') (x', zz) * cXY (y', x') (x, y) *
          ∑ zz'', ∑ y'', (∑ o, τY (y2, o2) (o, y'') * z (t, o) zz'') * cYZ (zz'', y'') (y', z') := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              { toFun := fun ⟨o2, x'', o, y'', zz'', y', x', z'⟩ => ⟨o2, x'', y', x', z', zz'', y'', o⟩
                invFun := fun ⟨o2, x'', y', x', z', zz'', y'', o⟩ => ⟨o2, x'', o, y'', zz'', y', x', z'⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ o2, ∑ x'', ∑ y', ∑ x', ∑ z', τX (x3, o3) (o2, x'') * cXZ (z', x'') (x', zz) * cXY (y', x') (x, y) *
          ∑ t1, RY (t, y2) (y', t1) * z (t1, o2) z' := by simp only [eY]
      _ = ∑ y', ∑ x', ∑ t1, RY (t, y2) (y', t1) * cXY (y', x') (x, y) *
          ∑ z', ∑ x'', (∑ o2, τX (x3, o3) (o2, x'') * z (t1, o2) z') * cXZ (z', x'') (x', zz) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              { toFun := fun ⟨o2, x'', y', x', z', t1⟩ => ⟨y', x', t1, z', x'', o2⟩
                invFun := fun ⟨y', x', t1, z', x'', o2⟩ => ⟨o2, x'', y', x', z', t1⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ y', ∑ x', ∑ t1, RY (t, y2) (y', t1) * cXY (y', x') (x, y) *
          ∑ t2, RX (t1, x3) (x', t2) * z (t2, o3) zz := by simp only [eX]
      _ = ∑ t2, z (t2, o3) zz * ∑ y', ∑ x', (∑ t1, RY (t, y2) (y', t1) * RX (t1, x3) (x', t2)) * cXY (y', x') (x, y) :=
          by
            simp only [Finset.mul_sum, Finset.sum_mul]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              { toFun := fun ⟨y', x', t1, t2⟩ => ⟨t2, y', x', t1⟩
                invFun := fun ⟨t2, y', x', t1⟩ => ⟨y', x', t1, t2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = _ := by simp only [eT]
  have AR : ∀ t y2 x3 o3, (∑ o2, ∑ x'', τX (x3, o3) (o2, x'') * ∑ o, ∑ y'', τY (y2, o2) (o, y'') *
      ∑ zz'', z (t, o) zz'' * FRs zz'' y'' x'') = W t y2 x3 o3 := by
    intro t y2 x3 o3
    simp only [hFRs, hW]
    calc _ = ∑ zz'', ∑ o, ∑ z1, ∑ y1, ∑ x2, z (t, o) zz'' * cXZ (zz'', x2) (x, z1) * cYZ (z1, y1) (y, zz) *
          ∑ y'', ∑ x'', (∑ o2, τX (x3, o3) (o2, x'') * τY (y2, o2) (o, y'')) * cXY (y'', x'') (x2, y1) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              { toFun := fun ⟨o2, x'', o, y'', zz'', z1, y1, x2⟩ => ⟨zz'', o, z1, y1, x2, y'', x'', o2⟩
                invFun := fun ⟨zz'', o, z1, y1, x2, y'', x'', o2⟩ => ⟨o2, x'', o, y'', zz'', z1, y1, x2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ zz'', ∑ o, ∑ z1, ∑ y1, ∑ x2, z (t, o) zz'' * cXZ (zz'', x2) (x, z1) * cYZ (z1, y1) (y, zz) *
          ∑ x1, ∑ o1, (∑ y3, cXY (y2, x3) (x1, y3) * τY (y3, o3) (o1, y1)) * τX (x1, o1) (o, x2) := by simp only [eO]
      _ = ∑ x1, ∑ y3, ∑ o1, ∑ y1, ∑ z1, cXY (y2, x3) (x1, y3) * τY (y3, o3) (o1, y1) * cYZ (z1, y1) (y, zz) *
          ∑ zz'', ∑ x2, (∑ o, τX (x1, o1) (o, x2) * z (t, o) zz'') * cXZ (zz'', x2) (x, z1) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              { toFun := fun ⟨zz'', o, z1, y1, x2, x1, o1, y3⟩ => ⟨x1, y3, o1, y1, z1, zz'', x2, o⟩
                invFun := fun ⟨x1, y3, o1, y1, z1, zz'', x2, o⟩ => ⟨zz'', o, z1, y1, x2, x1, o1, y3⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ x1, ∑ y3, ∑ o1, ∑ y1, ∑ z1, cXY (y2, x3) (x1, y3) * τY (y3, o3) (o1, y1) * cYZ (z1, y1) (y, zz) *
          ∑ t1, RX (t, x1) (x, t1) * z (t1, o1) z1 := by simp only [eX]
      _ = ∑ x1, ∑ y3, ∑ t1, cXY (y2, x3) (x1, y3) * RX (t, x1) (x, t1) *
          ∑ z1, ∑ y1, (∑ o1, τY (y3, o3) (o1, y1) * z (t1, o1) z1) * cYZ (z1, y1) (y, zz) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              { toFun := fun ⟨x1, y3, o1, y1, z1, t1⟩ => ⟨x1, y3, t1, z1, y1, o1⟩
                invFun := fun ⟨x1, y3, t1, z1, y1, o1⟩ => ⟨x1, y3, o1, y1, z1, t1⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
      _ = ∑ x1, ∑ y3, ∑ t1, cXY (y2, x3) (x1, y3) * RX (t, x1) (x, t1) *
          ∑ t2, RY (t1, y3) (y, t2) * z (t2, o3) zz := by simp only [eY]
      _ = _ := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              { toFun := fun ⟨x1, y3, t1, t2⟩ => ⟨t2, t1, y3, x1⟩
                invFun := fun ⟨t2, t1, y3, x1⟩ => ⟨x1, y3, t1, t2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl } _ _ (fun _ => by simp only [Equiv.coe_fn_mk]; ring)
  -- cancel `τ_X`, then `τ_Y`, then `z`
  have B1 : ∀ t y2, (fun p : O × X => ∑ o, ∑ y'', τY (y2, p.1) (o, y'') * ∑ zz'', z (t, o) zz'' * FLs zz'' y'' p.2) =
      (fun p : O × X => ∑ o, ∑ y'', τY (y2, p.1) (o, y'') * ∑ zz'', z (t, o) zz'' * FRs zz'' y'' p.2) := by
    intro t y2
    refine vec_eq_of_gram τX 1 one_ne_zero (by rw [hτX, one_smul]) _ _ fun i => ?_
    have h1 := AL t y2 i.1 i.2
    have h2 := AR t y2 i.1 i.2
    rw [← h2] at h1
    simpa only [Fintype.sum_prod_type] using h1
  have B2 : ∀ t x'', (fun p : O × Y => ∑ zz'', z (t, p.1) zz'' * FLs zz'' p.2 x'') =
      (fun p : O × Y => ∑ zz'', z (t, p.1) zz'' * FRs zz'' p.2 x'') := by
    intro t x''
    refine vec_eq_of_gram τY 1 one_ne_zero (by rw [hτY, one_smul]) _ _ fun i => ?_
    have h := congrFun (B1 t i.1) (i.2, x'')
    simpa only [Fintype.sum_prod_type] using h
  have B3 : ∀ y'' x'', (fun w : Zt => FLs w y'' x'') = (fun w : Zt => FRs w y'' x'') := by
    intro y'' x''
    refine vec_eq_of_gram z ν hν hz _ _ fun i => ?_
    exact congrFun (B2 i.1 x'') (i.2, y'')
  exact congrFun (B3 b c) a

end Generic

end SymPlGH.Paper.Section15Steps
