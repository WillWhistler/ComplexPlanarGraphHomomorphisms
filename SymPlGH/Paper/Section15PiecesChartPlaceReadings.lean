module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreSep
public import SymPlGH.Paper.Section15PiecesChartSummandAtPlace

/-!
# The places of a summand read in the signed coordinates at a cut (Lemma 15.72, Step 8)

For a special dagger Frobenius algebra `(μ, η)` of a calculus at a cut with signed coordinates `ω`
(`SignedFrobData`), a map `P` of the calculus from `X` to itself is read in the numbered coordinates of the fibre
algebra `F` as `ω(P)` (`SignedFrobData.fibreReading`). The reading is faithful and multiplicative on the maps of the
calculus, keeps the identity and commutes with the parity. A map with `μ (P ⊗ 1) = P μ` is read as the left
multiplication by `ω(P) u`; a map which is an ideal for `μ` on both sides is read as the multiplication by an even
central element. So the lifts cut by `e`, being objects of the calculus and ideals, are read as the multiplications by
orthogonal even central idempotents of `F` with the sum `1`, and a graded-simple summand of `F` lies in one of them.

* `SignedFrobData.fibreReading`: the reading of a map of the calculus in the fibre algebra;
* `SignedFrobData.fibreReading_mul`, `_idm`, `_eq_zero`, `_γ`: multiplicative, unital, faithful, even;
* `SignedFrobData.fibreReading_mul_left`, `fibreReading_mul_right`: the module maps are read as module maps of `F`;
* `SignedFrobData.fibreReading_eq_leftMat_of_left`: `μ (P ⊗ 1) = P μ` makes `ω(P)` the left multiplication by `ω(P) u`;
* `SignedFrobData.IsIdealMap`, `fibreReading_of_ideal`: an ideal map is read as the multiplication by an even central
  element;
* `SignedFrobData.exists_part_of_readings`: **a nonzero map read as the multiplication by a minimal even central
  idempotent lies under one of a family of orthogonal projections of the calculus with the sum `1`**, read as even
  central multiplications;
* `SignedFrobData.exists_part_of_ideals_tau`: the same, the parts given as ideal maps, the summand by its trace.

Paper: Lemma 15.72 (Step 8: under `e` each numbered summand lies in the lift at one place: a graded-simple summand of
the cut bundle is the sum of its parts in the lifts, these parts are graded ideals of the summand, the lifts cut by
`e` being objects of the calculus and ideals, so all but one of them vanish); Theorem 13.32.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped Kronecker BigOperators

variable {Fr : MatFrame.{u}} {K : CutCalc Fr} {ω : CutSignedCoords K}

namespace SignedFrobData

variable {X I : Fr.Obj} (D : SignedFrobData ω X I)

/-- **The reading of a map of the calculus in the fibre algebra**: `ω(P)` in the numbered coordinates. -/
def fibreReading (P : Matrix (Fr.L X) (Fr.L X) ℂ) : Matrix (Fin D.fibreAlgebra.N) (Fin D.fibreAlgebra.N) ℂ :=
  (ω.ω X X P).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm

theorem fibreReading_mul {P Q : Matrix (Fr.L X) (Fr.L X) ℂ} (hP : P ∈ K.maps X X) (hQ : Q ∈ K.maps X X) :
    D.fibreReading (P * Q) = D.fibreReading P * D.fibreReading Q := by
  unfold fibreReading
  rw [ω.comp Q P hQ hP, Matrix.submatrix_mul_equiv]

theorem fibreReading_idm : D.fibreReading (K.idm X) = 1 := by
  unfold fibreReading
  rw [ω.id, Matrix.submatrix_one_equiv]

theorem fibreReading_zero : D.fibreReading 0 = 0 := by
  unfold fibreReading
  rw [map_zero]
  rfl

theorem fibreReading_sub (P Q : Matrix (Fr.L X) (Fr.L X) ℂ) :
    D.fibreReading (P - Q) = D.fibreReading P - D.fibreReading Q := by
  unfold fibreReading
  rw [map_sub]
  rfl

theorem fibreReading_sum {ι : Type} (s : Finset ι) (f : ι → Matrix (Fr.L X) (Fr.L X) ℂ) :
    D.fibreReading (∑ c ∈ s, f c) = ∑ c ∈ s, D.fibreReading (f c) := by
  unfold fibreReading
  rw [map_sum]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]

theorem fibreReading_eq_zero {P : Matrix (Fr.L X) (Fr.L X) ℂ} (hP : P ∈ K.maps X X) (h : D.fibreReading P = 0) :
    P = 0 := by
  refine ω.faithful P hP ?_
  ext a b
  have := congrFun (congrFun h (D.fibreAlgebraE a)) (D.fibreAlgebraE b)
  simpa [fibreReading] using this

theorem fibreReading_γ {P : Matrix (Fr.L X) (Fr.L X) ℂ} (hP : P ∈ K.maps X X) :
    D.fibreAlgebra.γ * D.fibreReading P = D.fibreReading P * D.fibreAlgebra.γ := by
  rw [D.fibreAlgebra_γ]
  unfold fibreReading
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ω.even P hP]

theorem fibreReading_kron_one (P : Matrix (Fr.L X) (Fr.L X) ℂ) :
    D.fibreReading P ⊗ₖ (1 : Matrix (Fin D.fibreAlgebra.N) (Fin D.fibreAlgebra.N) ℂ) =
      ((ω.ω X X P ⊗ₖ (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix (ω.split X X) (ω.split X X)).submatrix
        (pairNumbering ω D.fibreAlgebraE).symm (pairNumbering ω D.fibreAlgebraE).symm := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.submatrix_apply, pairNumbering, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map, Matrix.kroneckerMap_apply, fibreReading]
  simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]

theorem fibreReading_one_kron (P : Matrix (Fr.L X) (Fr.L X) ℂ) :
    (1 : Matrix (Fin D.fibreAlgebra.N) (Fin D.fibreAlgebra.N) ℂ) ⊗ₖ D.fibreReading P =
      (((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω X X P).submatrix (ω.split X X) (ω.split X X)).submatrix
        (pairNumbering ω D.fibreAlgebraE).symm (pairNumbering ω D.fibreAlgebraE).symm := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.submatrix_apply, pairNumbering, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map, Matrix.kroneckerMap_apply, fibreReading]
  simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq]

/-- **A map of right modules is read as a map of right modules of `F`**: if `μ (P ⊗ 1) = P μ`, then
`ω(P)(x y) = (ω(P) x) y`. -/
theorem fibreReading_mul_left {P : Matrix (Fr.L X) (Fr.L X) ℂ} (hP : P ∈ K.maps X X)
    (hPI : Fr.prodMap P (K.idm X) ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (h : D.μ * Fr.prodMap P (K.idm X) = P * D.μ) (x y : Fin D.fibreAlgebra.N → ℂ) :
    D.fibreReading P *ᵥ D.fibreAlgebra.mul x y = D.fibreAlgebra.mul (D.fibreReading P *ᵥ x) y := by
  have hω : ω.ω _ _ D.μ * (ω.ω X X P ⊗ₖ (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix (ω.split X X) (ω.split X X) =
      ω.ω X X P * ω.ω _ _ D.μ := by
    have := congrArg (ω.ω (Fr.prod X X) X) h
    rwa [ω.comp _ _ hPI D.mμ, ω.comp _ _ D.mμ hP, ω.prod _ _ hP D.mI, ω.id] at this
  have hm : D.fibreReading P * D.fibreAlgebra.m =
      D.fibreAlgebra.m * (D.fibreReading P ⊗ₖ (1 : Matrix (Fin D.fibreAlgebra.N) (Fin D.fibreAlgebra.N) ℂ)) := by
    rw [D.fibreAlgebra_m, D.fibreReading_kron_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.submatrix_mul_equiv, hω]
    unfold fibreReading
    rw [Matrix.submatrix_mul_equiv]
  simp only [FinSuperStarAlgebra.mul]
  rw [Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, kron_mulVec_vecTensor, Matrix.one_mulVec]

/-- **A map of left modules is read as a map of left modules of `F`**: if `μ (1 ⊗ P) = P μ`, then
`ω(P)(x y) = x (ω(P) y)`. -/
theorem fibreReading_mul_right {P : Matrix (Fr.L X) (Fr.L X) ℂ} (hP : P ∈ K.maps X X)
    (hIP : Fr.prodMap (K.idm X) P ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (h : D.μ * Fr.prodMap (K.idm X) P = P * D.μ) (x y : Fin D.fibreAlgebra.N → ℂ) :
    D.fibreReading P *ᵥ D.fibreAlgebra.mul x y = D.fibreAlgebra.mul x (D.fibreReading P *ᵥ y) := by
  have hω : ω.ω _ _ D.μ * ((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω X X P).submatrix (ω.split X X) (ω.split X X) =
      ω.ω X X P * ω.ω _ _ D.μ := by
    have := congrArg (ω.ω (Fr.prod X X) X) h
    rwa [ω.comp _ _ hIP D.mμ, ω.comp _ _ D.mμ hP, ω.prod _ _ D.mI hP, ω.id] at this
  have hm : D.fibreReading P * D.fibreAlgebra.m =
      D.fibreAlgebra.m * ((1 : Matrix (Fin D.fibreAlgebra.N) (Fin D.fibreAlgebra.N) ℂ) ⊗ₖ D.fibreReading P) := by
    rw [D.fibreAlgebra_m, D.fibreReading_one_kron, Matrix.mul_smul, Matrix.smul_mul, Matrix.submatrix_mul_equiv, hω]
    unfold fibreReading
    rw [Matrix.submatrix_mul_equiv]
  simp only [FinSuperStarAlgebra.mul]
  rw [Matrix.mulVec_mulVec, hm, ← Matrix.mulVec_mulVec, kron_mulVec_vecTensor, Matrix.one_mulVec]

/-- **A map of right modules is read as a left multiplication**: if `μ (P ⊗ 1) = P μ`, then
`ω(P) = L_{ω(P) u}` in `F`. -/
theorem fibreReading_eq_leftMat_of_left {P : Matrix (Fr.L X) (Fr.L X) ℂ} (hP : P ∈ K.maps X X)
    (hPI : Fr.prodMap P (K.idm X) ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (h : D.μ * Fr.prodMap P (K.idm X) = P * D.μ) :
    D.fibreReading P = D.fibreAlgebra.leftMat (D.fibreReading P *ᵥ D.fibreAlgebra.u) := by
  refine FinSuperStarAlgebra.mat_ext_mulVec fun z => ?_
  rw [leftMat_mulVec, ← D.fibreReading_mul_left hP hPI h, one_mul']

/-- **The trace of the element of a map is its closure against the unit**: for `c = 1`,
`τ(ω(P) u) = ω(η^* P η)` at the point of `I`. -/
theorem τ_fibreReading_unit (hc1 : D.c = 1) {P : Matrix (Fr.L X) (Fr.L X) ℂ} (hP : P ∈ K.maps X X)
    (hPη : P * D.η ∈ K.maps I X) :
    D.fibreAlgebra.τ (D.fibreReading P *ᵥ D.fibreAlgebra.u) = ω.ω I I (D.ηᴴ * (P * D.η)) D.i0 D.i0 := by
  have hω : ω.ω I I (D.ηᴴ * (P * D.η)) = (ω.ω I X D.η)ᴴ * (ω.ω X X P * ω.ω I X D.η) := by
    rw [ω.comp _ _ hPη D.mηH, ω.comp _ _ D.mη hP, ω.adj _ D.mη]
  have hu : D.fibreAlgebra.u = fun i => ω.ω I X D.η (D.fibreAlgebraE.symm i) D.i0 := by
    rw [D.fibreAlgebra_u, hc1, inv_one, one_smul]
  set η' : Matrix (Fin D.fibreAlgebra.N) (ω.S I) ℂ := (ω.ω I X D.η).submatrix D.fibreAlgebraE.symm id with hη'
  have hm : η'ᴴ * (D.fibreReading P * η') = ((ω.ω I X D.η)ᴴ * (ω.ω X X P * ω.ω I X D.η)).submatrix id id := by
    rw [hη', Matrix.conjTranspose_submatrix]
    unfold fibreReading
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  have hv : D.fibreReading P *ᵥ D.fibreAlgebra.u = fun n => (D.fibreReading P * η') n D.i0 := by
    funext n
    rw [hu, Matrix.mul_apply]
    rfl
  rw [hω, ← Matrix.submatrix_id_id ((ω.ω I X D.η)ᴴ * (ω.ω X X P * ω.ω I X D.η)), ← hm, hv, Matrix.mul_apply]
  simp only [FinSuperStarAlgebra.τ, dotProduct, hu, Matrix.conjTranspose_apply, Pi.star_apply, hη',
    Matrix.submatrix_apply, id]

/-- **An ideal map of the algebra**: a map of the calculus from `X` to itself with `μ (P ⊗ 1) = P μ = μ (1 ⊗ P)`, the
two products being maps of the calculus. -/
def IsIdealMap (P : Matrix (Fr.L X) (Fr.L X) ℂ) : Prop :=
  P ∈ K.maps X X ∧ Fr.prodMap P (K.idm X) ∈ K.maps (Fr.prod X X) (Fr.prod X X) ∧
    Fr.prodMap (K.idm X) P ∈ K.maps (Fr.prod X X) (Fr.prod X X) ∧
    D.μ * Fr.prodMap P (K.idm X) = P * D.μ ∧ D.μ * Fr.prodMap (K.idm X) P = P * D.μ

/-- **An ideal map is read as the multiplication by an even central element** of `F`. -/
theorem fibreReading_of_ideal {P : Matrix (Fr.L X) (Fr.L X) ℂ} (hP : D.IsIdealMap P) :
    D.fibreAlgebra.EvenCentral (D.fibreReading P *ᵥ D.fibreAlgebra.u) ∧
      D.fibreReading P = D.fibreAlgebra.leftMat (D.fibreReading P *ᵥ D.fibreAlgebra.u) :=
  evenCentral_of_bimodule _ (D.fibreReading_mul_left hP.1 hP.2.1 hP.2.2.2.1)
    (D.fibreReading_mul_right hP.1 hP.2.2.1 hP.2.2.2.2) (D.fibreReading_γ hP.1)

/-- **A nonzero map read as the multiplication by a minimal even central idempotent lies under one part**
(Lemma 15.72, Step 8): let `Θ_c` (`c ∈ s`) be self-adjoint orthogonal idempotent maps of the calculus with the sum
`1_X`, read as the left multiplications by even central `q_c`. If a self-adjoint idempotent map `G ≠ 0` is read as the
left multiplication by an even central `p`, minimal among the even central idempotents, then `Θ_c G = G` for some
`c ∈ s`. -/
theorem exists_part_of_readings
    (hcomp : ∀ P Q : Matrix (Fr.L X) (Fr.L X) ℂ, P ∈ K.maps X X → Q ∈ K.maps X X → P * Q ∈ K.maps X X)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (Θ : ι → Matrix (Fr.L X) (Fr.L X) ℂ)
    (hΘm : ∀ c ∈ s, Θ c ∈ K.maps X X) (hΘh : ∀ c ∈ s, (Θ c)ᴴ = Θ c) (hΘi : ∀ c ∈ s, Θ c * Θ c = Θ c)
    (hΘo : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → Θ c * Θ c' = 0) (hΘs : ∑ c ∈ s, Θ c = K.idm X)
    (q : ι → Fin D.fibreAlgebra.N → ℂ) (hq : ∀ c ∈ s, D.fibreAlgebra.EvenCentral (q c))
    (hqr : ∀ c ∈ s, D.fibreReading (Θ c) = D.fibreAlgebra.leftMat (q c))
    {G : Matrix (Fr.L X) (Fr.L X) ℂ} (hGm : G ∈ K.maps X X) (hGh : Gᴴ = G) (hGG : G * G = G)
    {p : Fin D.fibreAlgebra.N → ℂ} (hGr : D.fibreReading G = D.fibreAlgebra.leftMat p)
    (hp : D.fibreAlgebra.EvenCentral p)
    (hmin : D.fibreAlgebra.mul p p = p → ∀ e, D.fibreAlgebra.EvenCentral e → D.fibreAlgebra.mul e e = e →
      D.fibreAlgebra.mul e p = e → e = 0 ∨ e = p)
    (hG0 : G ≠ 0) :
    ∃ c ∈ s, Θ c * G = G := by
  have hpp : D.fibreAlgebra.mul p p = p := by
    apply leftMat_injective_apply
    rw [leftMat_mul, ← hGr, ← D.fibreReading_mul hGm hGm, hGG]
  have hp0 : p ≠ 0 := fun h0 => hG0 (D.fibreReading_eq_zero hGm (by rw [hGr, h0, map_zero]))
  have hqq : ∀ c c' : s, D.fibreAlgebra.mul (q c) (q c') = if c = c' then q c else 0 := by
    intro c c'
    apply leftMat_injective_apply
    rw [leftMat_mul, ← hqr c c.2, ← hqr c' c'.2, ← D.fibreReading_mul (hΘm c c.2) (hΘm c' c'.2)]
    split_ifs with h
    · rw [h, hΘi c' c'.2, hqr c' c'.2]
    · rw [hΘo c c.2 c' c'.2 (fun e => h (Subtype.ext e)), D.fibreReading_zero, map_zero]
  have hsum : ∑ c : s, q c = D.fibreAlgebra.u := by
    apply leftMat_injective_apply
    rw [map_sum, leftMat_u, Finset.sum_coe_sort s (fun c => D.fibreAlgebra.leftMat (q c)),
      ← Finset.sum_congr rfl hqr, ← D.fibreReading_sum, hΘs, D.fibreReading_idm]
  obtain ⟨c, hc, -⟩ := exists_unique_ideal_of_minimal (A := D.fibreAlgebra) (fun c : s => q c)
    (fun c => hq c c.2) hqq hsum hp hpp hp0 (hmin hpp)
  have hGT : G * Θ c = G := by
    have hm := hcomp G (Θ c) hGm (hΘm c c.2)
    have h0 : D.fibreReading (G * Θ c - G) = 0 := by
      rw [D.fibreReading_sub, D.fibreReading_mul hGm (hΘm c c.2), hGr, hqr c c.2, ← leftMat_mul, hc, sub_self]
    exact sub_eq_zero.mp (D.fibreReading_eq_zero (Submodule.sub_mem _ hm hGm) h0)
  refine ⟨c, c.2, ?_⟩
  have := congrArg Matrix.conjTranspose hGT
  rwa [Matrix.conjTranspose_mul, hGh, hΘh c c.2] at this

/-- **The same, the parts given as ideal maps and the summand by its trace** (Lemma 15.72, Step 8): when all the
graded-simple summands of `F` have the dimension `d > 0`, an even central idempotent of trace `d` is the unit of one
summand, hence minimal; the parts, ideals for `μ`, are read as the multiplications by even central elements. -/
theorem exists_part_of_ideals_tau
    (hcomp : ∀ P Q : Matrix (Fr.L X) (Fr.L X) ℂ, P ∈ K.maps X X → Q ∈ K.maps X X → P * Q ∈ K.maps X X)
    {dim : ℕ} (hd0 : 0 < dim) (hd : ∀ (Z : D.fibreAlgebra.EvenBlocks) l, Z.k l = dim)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (Θ : ι → Matrix (Fr.L X) (Fr.L X) ℂ)
    (hΘI : ∀ c ∈ s, D.IsIdealMap (Θ c)) (hΘh : ∀ c ∈ s, (Θ c)ᴴ = Θ c) (hΘi : ∀ c ∈ s, Θ c * Θ c = Θ c)
    (hΘo : ∀ c ∈ s, ∀ c' ∈ s, c ≠ c' → Θ c * Θ c' = 0) (hΘs : ∑ c ∈ s, Θ c = K.idm X)
    {G : Matrix (Fr.L X) (Fr.L X) ℂ} (hGm : G ∈ K.maps X X) (hGh : Gᴴ = G) (hGG : G * G = G)
    {p : Fin D.fibreAlgebra.N → ℂ} (hGr : D.fibreReading G = D.fibreAlgebra.leftMat p)
    (hp : D.fibreAlgebra.EvenCentral p) (hτ : D.fibreAlgebra.τ p = dim) (hG0 : G ≠ 0) :
    ∃ c ∈ s, Θ c * G = G :=
  D.exists_part_of_readings hcomp s Θ (fun c hc => (hΘI c hc).1) hΘh hΘi hΘo hΘs
    (fun c => D.fibreReading (Θ c) *ᵥ D.fibreAlgebra.u) (fun c hc => (D.fibreReading_of_ideal (hΘI c hc)).1)
    (fun c hc => (D.fibreReading_of_ideal (hΘI c hc)).2) hGm hGh hGG hGr hp
    (fun hpp e he hee hep => by
      obtain ⟨Z⟩ := nonempty_evenBlocks D.fibreAlgebra
      obtain ⟨l, rfl⟩ := eq_block_of_τ D.fibreAlgebra_special Z hd0 (hd Z) hp hpp hτ
      exact Z.z_minimal l he hee hep) hG0

end SignedFrobData

end SymPlGH.Paper.Section15Steps
