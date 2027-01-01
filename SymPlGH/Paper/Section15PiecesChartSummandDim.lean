module

public import SymPlGH.Paper.Section15PiecesT2_1572Coords
public import SymPlGH.Paper.Section15PiecesChartSignedFibre

/-!
# Every summand of the fibre algebra at a cut has the residual dimension (Lemma 15.72, Step 8)

In the calculus of the lifts at a cut `e`, the bundled product `μ = m̲` of `𝔄̲` and the bundled centre projection `Ẑ`
are maps of the lifts, and the relations of Step 3 hold for them: `μ μ^* = s · 1_e` and the column
`μ (1 ⊗ Ẑ) μ^* = s d⁻¹ · 1_e`. Signed coordinates `ω` at `e` read maps of the lifts functorially, with products and
adjoints, so they carry the column to the coordinates. When a finite `*`-superalgebra `A` is presented in these
coordinates, its product `c` times the reading of `μ` and its separability operator the reading of `Ẑ`, the
column of `A` is `m (1 ⊗ sep) mᴴ = d⁻¹ · 1` as soon as `A` is special, `m mᴴ = 1`; so every summand of `A` has the
dimension `d`.

* `omega_column`: **the column in the coordinates at `e`**: `ω(μ) (1 ⊗ ω(Ẑ)) ω(μ)^* = r · 1`;
* `omega_special`: the same reading of `μ μ^* = s · 1_e`;
* `presented_column`: the column of a presented algebra, `m (1 ⊗ sep) mᴴ = (c c̄ κ r) · 1`, `sep = κ ω(Ẑ)`;
* `presented_column_of_special`: **the column of a special presented algebra**, `m (1 ⊗ sep) mᴴ = d⁻¹ · 1`;
* `presented_blocks_k`: **every summand of the presented algebra has the dimension `d`**;
* `blocks_k_of_centreG`, `omega_centreGram`, `presented_centreG`, `presented_blocks_k_of_gram`: **the same from the Gram
  of the centre**, `D μ (D ⊗ D) μ^* D = λ · D` (the relation `Gr = (d |Γ|)⁻¹ Z` of Step 3), `D` read as `sep`;
* `presented_summandAlg_gradedSimple`: the summand fibre of an even central self-adjoint idempotent of trace `d` is
  graded-simple, of dimension `d`.

Paper: Lemma 15.72 (Step 8, *the calculus of the lifts*: the relations of Step 3 are read in the coordinates at `e`,
and all summands have the dimension `d`); Lemma 15.63 (Step 3); Theorem 13.32(a)(i).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped Kronecker BigOperators

section Calculus

variable {Fr : MatFrame.{u}} {K : CutCalc Fr} (ω : CutSignedCoords K) {X : Fr.Obj}
  (μ : Matrix (Fr.L X) (Fr.L (Fr.prod X X)) ℂ) (Zh : Matrix (Fr.L X) (Fr.L X) ℂ)

/-- **The column in the coordinates at the cut** (Lemma 15.72, Step 8): a relation `μ (1 ⊗ Ẑ) μ^* = r · 1_e` among
maps of the calculus reads as `ω(μ) (1 ⊗ ω(Ẑ)) ω(μ)^* = r · 1`, the product `1 ⊗ ω(Ẑ)` through the splitting of
the coordinates of `X ⊗ X`. -/
theorem omega_column (r : ℂ) (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X))
    (hI : K.idm X ∈ K.maps X X) (hZ : Zh ∈ K.maps X X)
    (hP : Fr.prodMap (K.idm X) Zh ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (hPμ : Fr.prodMap (K.idm X) Zh * μᴴ ∈ K.maps X (Fr.prod X X))
    (hrel : μ * Fr.prodMap (K.idm X) Zh * μᴴ = r • K.idm X) :
    ω.ω _ _ μ * ((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω X X Zh).submatrix (ω.split X X) (ω.split X X) *
      (ω.ω _ _ μ)ᴴ = r • 1 := by
  have h := congrArg (ω.ω X X) hrel
  rw [Matrix.mul_assoc, ω.comp _ _ hPμ hμ, ω.comp _ _ hμH hP, ω.prod _ _ hI hZ, ω.id, ω.adj _ hμ,
    LinearMap.map_smul, ω.id] at h
  rw [← h, Matrix.mul_assoc]

/-- **The special relation in the coordinates at the cut**: `μ μ^* = s · 1_e` reads as `ω(μ) ω(μ)^* = s · 1`. -/
theorem omega_special (s : ℂ) (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X))
    (hspec : μ * μᴴ = s • K.idm X) : ω.ω _ _ μ * (ω.ω _ _ μ)ᴴ = s • 1 := by
  have h := congrArg (ω.ω X X) hspec
  rw [ω.comp _ _ hμH hμ, ω.adj _ hμ, LinearMap.map_smul, ω.id] at h
  exact h

/-- The coordinates of `X ⊗ X`, through the splitting and a numbering `E` of the coordinates of `X`. -/
def pairNumbering {N : ℕ} (E : ω.S X ≃ Fin N) : ω.S (Fr.prod X X) ≃ Fin N × Fin N :=
  (ω.split X X).trans (E.prodCongr E)

variable {A : FinSuperStarAlgebra}

/-- The product `1 ⊗ ω(Ẑ)` read through the numbering is `1 ⊗ sep` for a presented separability operator. -/
theorem one_kron_presented (E : ω.S X ≃ Fin A.N) :
    ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ (ω.ω X X Zh).submatrix E.symm E.symm) =
      (((1 : Matrix (ω.S X) (ω.S X) ℂ) ⊗ₖ ω.ω X X Zh).submatrix (ω.split X X) (ω.split X X)).submatrix
        (pairNumbering ω E).symm (pairNumbering ω E).symm := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kroneckerMap_apply, submatrix_apply, pairNumbering, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.apply_symm_apply, Prod.map]
  show (1 : Matrix (Fin A.N) (Fin A.N) ℂ) i k * _ = (1 : Matrix (ω.S X) (ω.S X) ℂ) (E.symm i) (E.symm k) * _
  by_cases hik : i = k
  · subst hik; simp
  · simp [Matrix.one_apply_ne hik, Matrix.one_apply_ne (E.symm.injective.ne hik)]

/-- **The column of a presented algebra** (Lemma 15.72, Step 8): if the product of `A` is `c` times the reading of
`μ` and its separability operator is the reading of `Ẑ`, through a numbering `E` of the coordinates of `X`, the
relation `μ (1 ⊗ Ẑ) μ^* = r · 1_e` gives `m (1 ⊗ sep) mᴴ = (c c̄ κ r) · 1` when `sep` is `κ`
times the reading of `Ẑ`. -/
theorem presented_column (E : ω.S X ≃ Fin A.N) (c κ r : ℂ)
    (hm : A.m = c • (ω.ω _ _ μ).submatrix E.symm (pairNumbering ω E).symm)
    (hsep : A.sep = κ • (ω.ω X X Zh).submatrix E.symm E.symm)
    (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X))
    (hI : K.idm X ∈ K.maps X X) (hZ : Zh ∈ K.maps X X)
    (hP : Fr.prodMap (K.idm X) Zh ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (hPμ : Fr.prodMap (K.idm X) Zh * μᴴ ∈ K.maps X (Fr.prod X X))
    (hrel : μ * Fr.prodMap (K.idm X) Zh * μᴴ = r • K.idm X) :
    A.m * ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ A.sep) * A.mᴴ = (c * star c * (κ * r)) • 1 := by
  have h := omega_column ω μ Zh r hμ hμH hI hZ hP hPμ hrel
  rw [hm, hsep, Matrix.kronecker_smul, one_kron_presented ω Zh E, conjTranspose_smul, conjTranspose_submatrix]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, h]
  have e : (r • (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix E.symm E.symm = r • (1 : Matrix (Fin A.N) (Fin A.N) ℂ) :=
    Matrix.ext fun i j => by simp [Matrix.one_apply, E.symm.injective.eq_iff]
  rw [e, smul_smul]
  congr 1
  ring

/-- The product `m mᴴ` of a presented algebra: `μ μ^* = s · 1_e` gives `m mᴴ = (c c̄ s) · 1`. -/
theorem presented_special (E : ω.S X ≃ Fin A.N) (c s : ℂ)
    (hm : A.m = c • (ω.ω _ _ μ).submatrix E.symm (pairNumbering ω E).symm)
    (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X))
    (hspec : μ * μᴴ = s • K.idm X) : A.m * A.mᴴ = (c * star c * s) • 1 := by
  have h := omega_special ω μ s hμ hμH hspec
  rw [hm, conjTranspose_smul, conjTranspose_submatrix]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [submatrix_mul_equiv, h]
  have e : (s • (1 : Matrix (ω.S X) (ω.S X) ℂ)).submatrix E.symm E.symm = s • (1 : Matrix (Fin A.N) (Fin A.N) ℂ) :=
    Matrix.ext fun i j => by simp [Matrix.one_apply, E.symm.injective.eq_iff]
  rw [e, smul_smul, mul_comm (star c) c]

/-- **The column of a special presented algebra** (Lemma 15.72, Step 8): with the relations of Step 3 in the
calculus at the cut, `μ μ^* = s · 1_e` and `μ (1 ⊗ Ẑ) μ^* = r · 1_e` with `κ r = s d⁻¹`, a presented algebra with `m mᴴ = 1` has the
column `m (1 ⊗ sep) mᴴ = d⁻¹ · 1`. -/
theorem presented_column_of_special (hsp : A.m * A.mᴴ = 1) (E : ω.S X ≃ Fin A.N) (c κ r s : ℂ) (d : ℕ)
    (hm : A.m = c • (ω.ω _ _ μ).submatrix E.symm (pairNumbering ω E).symm)
    (hsep : A.sep = κ • (ω.ω X X Zh).submatrix E.symm E.symm)
    (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X))
    (hI : K.idm X ∈ K.maps X X) (hZ : Zh ∈ K.maps X X)
    (hP : Fr.prodMap (K.idm X) Zh ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (hPμ : Fr.prodMap (K.idm X) Zh * μᴴ ∈ K.maps X (Fr.prod X X))
    (hspec : μ * μᴴ = s • K.idm X)
    (hrel : μ * Fr.prodMap (K.idm X) Zh * μᴴ = r • K.idm X) (hr : κ * r = s * ((d : ℂ))⁻¹) :
    A.m * ((1 : Matrix (Fin A.N) (Fin A.N) ℂ) ⊗ₖ A.sep) * A.mᴴ = ((d : ℂ))⁻¹ • 1 := by
  rw [presented_column ω μ Zh E c κ r hm hsep hμ hμH hI hZ hP hPμ hrel, hr]
  have hs := presented_special ω μ E c s hm hμ hμH hspec
  rw [hsp] at hs
  by_cases hN : IsEmpty (Fin A.N)
  · ext i
    exact (hN.false i).elim
  · rw [not_isEmpty_iff] at hN
    obtain ⟨i⟩ := hN
    have h1 : c * star c * s = 1 := by
      have := congrFun (congrFun hs i) i
      simpa [Matrix.one_apply] using this.symm
    rw [← mul_assoc, h1, one_mul]

/-- **Every summand of the presented fibre algebra has the dimension `d`** (Lemma 15.72, Step 8: all summands have
the dimension `d`): the column of Step 3, read in the coordinates at the cut, fixes the dimensions of the blocks. -/
theorem presented_blocks_k (hsp : A.m * A.mᴴ = 1) (E : ω.S X ≃ Fin A.N) (c κ r s : ℂ) {d : ℕ} (hd0 : 0 < d)
    (hm : A.m = c • (ω.ω _ _ μ).submatrix E.symm (pairNumbering ω E).symm)
    (hsep : A.sep = κ • (ω.ω X X Zh).submatrix E.symm E.symm)
    (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X))
    (hI : K.idm X ∈ K.maps X X) (hZ : Zh ∈ K.maps X X)
    (hP : Fr.prodMap (K.idm X) Zh ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (hPμ : Fr.prodMap (K.idm X) Zh * μᴴ ∈ K.maps X (Fr.prod X X))
    (hspec : μ * μᴴ = s • K.idm X)
    (hrel : μ * Fr.prodMap (K.idm X) Zh * μᴴ = r • K.idm X) (hr : κ * r = s * ((d : ℂ))⁻¹) :
    ∀ (Z : A.EvenBlocks) l, Z.k l = d :=
  blocks_k_of_column hsp hd0
    (presented_column_of_special ω μ Zh hsp E c κ r s d hm hsep hμ hμH hI hZ hP hPμ hspec hrel hr)

/-- **The summand fibre of the presented algebra is graded-simple of dimension `d`** (Lemma 15.72, Step 8: the part
of the cut bundle at a numbered summand is one graded-simple summand of dimension `d`): for an even central
self-adjoint idempotent `p` of trace `d`. -/
theorem presented_summandAlg_gradedSimple (hsp : A.m * A.mᴴ = 1) (E : ω.S X ≃ Fin A.N) (c κ r s : ℂ) {d : ℕ}
    (hd0 : 0 < d)
    (hm : A.m = c • (ω.ω _ _ μ).submatrix E.symm (pairNumbering ω E).symm)
    (hsep : A.sep = κ • (ω.ω X X Zh).submatrix E.symm E.symm)
    (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X))
    (hI : K.idm X ∈ K.maps X X) (hZ : Zh ∈ K.maps X X)
    (hP : Fr.prodMap (K.idm X) Zh ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (hPμ : Fr.prodMap (K.idm X) Zh * μᴴ ∈ K.maps X (Fr.prod X X))
    (hspec : μ * μᴴ = s • K.idm X)
    (hrel : μ * Fr.prodMap (K.idm X) Zh * μᴴ = r • K.idm X) (hr : κ * r = s * ((d : ℂ))⁻¹)
    {p : Fin A.N → ℂ} (hp : A.EvenCentral p) (hpp : A.mul p p = p) (hps : A.sstar p = p) (hτ : A.τ p = d) :
    (summandAlg A p hp hpp hps).GradedSimple ∧ (summandAlg A p hp hpp hps).N = d :=
  summandAlg_gradedSimple hsp hd0
    (presented_blocks_k ω μ Zh hsp E c κ r s hd0 hm hsep hμ hμH hI hZ hP hPμ hspec hrel hr) hp hpp hps hτ

/-! ### The Gram of the centre: equal dimensions -/

/-- **The Gram of the centre fixes the dimensions of the summands** (Lemma 15.63, Step 3, *equal dimensions*, read in
coordinates): for a special `A`, `G = sep m (sep ⊗ sep) mᴴ sep = d⁻¹ · sep` makes every summand of the dimension
`d`, `G` having the eigenvalue `k_l⁻¹` on the unit of the block `l`. -/
theorem blocks_k_of_centreG (hsp : A.m * A.mᴴ = 1) {d : ℕ} (hG : A.centreG = ((d : ℂ))⁻¹ • A.sep)
    (Z : A.EvenBlocks) (l : Fin Z.r) : Z.k l = d := by
  have h := Z.centreG_mulVec_z hsp l
  rw [hG, smul_mulVec, sep_mulVec_evenCentral hsp (Z.central l)] at h
  have e : (((d : ℂ))⁻¹ - ((Z.k l : ℂ))⁻¹) • Z.z l = 0 := by rw [sub_smul, h, sub_self]
  have e' := (smul_eq_zero.mp e).resolve_right (Z.ne l)
  have : (Z.k l : ℂ) = d := (inv_injective (sub_eq_zero.mp e')).symm
  exact_mod_cast this

/-- **The Gram of the centre in the coordinates at the cut** (Lemma 15.72, Step 8): a relation
`D μ (D ⊗ D) μ^* D = λ · D` among maps of the calculus reads as the same relation of the readings, the product
`ω(D) ⊗ ω(D)` through the splitting. -/
theorem omega_centreGram (Dm : Matrix (Fr.L X) (Fr.L X) ℂ) (lam : ℂ)
    (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X)) (hD : Dm ∈ K.maps X X)
    (hP : Fr.prodMap Dm Dm ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (h1 : Dm * μ ∈ K.maps (Fr.prod X X) X) (h2 : Dm * μ * Fr.prodMap Dm Dm ∈ K.maps (Fr.prod X X) X)
    (h3 : Dm * μ * Fr.prodMap Dm Dm * μᴴ ∈ K.maps X X)
    (hrel : Dm * μ * Fr.prodMap Dm Dm * μᴴ * Dm = lam • Dm) :
    ω.ω X X Dm * ω.ω _ _ μ * (ω.ω X X Dm ⊗ₖ ω.ω X X Dm).submatrix (ω.split X X) (ω.split X X) *
      (ω.ω _ _ μ)ᴴ * ω.ω X X Dm = lam • ω.ω X X Dm := by
  have h := congrArg (ω.ω X X) hrel
  rw [ω.comp _ _ hD h3, ω.comp _ _ hμH h2, ω.comp _ _ hP h1, ω.comp _ _ hμ hD, ω.prod _ _ hD hD, ω.adj _ hμ,
    LinearMap.map_smul] at h
  exact h

/-- The product `Y₁ ⊗ Y₂` read through the numbering. -/
theorem kron_presented (E : ω.S X ≃ Fin A.N) (Y₁ Y₂ : Matrix (ω.S X) (ω.S X) ℂ) :
    (Y₁.submatrix E.symm E.symm ⊗ₖ Y₂.submatrix E.symm E.symm) =
      ((Y₁ ⊗ₖ Y₂).submatrix (ω.split X X) (ω.split X X)).submatrix (pairNumbering ω E).symm
        (pairNumbering ω E).symm := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kroneckerMap_apply, submatrix_apply, pairNumbering, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.apply_symm_apply, Prod.map]

/-- **The Gram of the centre of a presented algebra** (Lemma 15.72, Step 8): if the product of `A` is `c` times the
reading of `μ` and its separability operator `κ` times the reading of `D`, the relation `D μ (D ⊗ D) μ^* D = λ · D`
gives `G = (κ³ c c̄ λ) · sep`. -/
theorem presented_centreG (Dm : Matrix (Fr.L X) (Fr.L X) ℂ) (E : ω.S X ≃ Fin A.N) (c κ lam : ℂ)
    (hm : A.m = c • (ω.ω _ _ μ).submatrix E.symm (pairNumbering ω E).symm)
    (hsep : A.sep = κ • (ω.ω X X Dm).submatrix E.symm E.symm)
    (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X)) (hD : Dm ∈ K.maps X X)
    (hP : Fr.prodMap Dm Dm ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (h1 : Dm * μ ∈ K.maps (Fr.prod X X) X) (h2 : Dm * μ * Fr.prodMap Dm Dm ∈ K.maps (Fr.prod X X) X)
    (h3 : Dm * μ * Fr.prodMap Dm Dm * μᴴ ∈ K.maps X X)
    (hrel : Dm * μ * Fr.prodMap Dm Dm * μᴴ * Dm = lam • Dm) :
    A.centreG = (κ * κ * κ * (c * star c) * lam) • A.sep := by
  have h := omega_centreGram ω μ Dm lam hμ hμH hD hP h1 h2 h3 hrel
  unfold centreG
  rw [hm, hsep, Matrix.smul_kronecker, Matrix.kronecker_smul, kron_presented ω E, conjTranspose_smul,
    conjTranspose_submatrix]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv, h]
  rw [show ((lam • ω.ω X X Dm).submatrix E.symm E.symm) = lam • (ω.ω X X Dm).submatrix E.symm E.symm from rfl,
    smul_smul]
  congr 1
  ring

/-- **Every summand of a special presented algebra has the dimension `d`, by the Gram of the centre** (Lemma 15.72,
Step 8, with the relation `Gr = (d |Γ|)⁻¹ Z` of Step 3): when `D μ (D ⊗ D) μ^* D = λ · D` in the calculus and
`κ³ c c̄ λ = d⁻¹`. -/
theorem presented_blocks_k_of_gram (hsp : A.m * A.mᴴ = 1) (Dm : Matrix (Fr.L X) (Fr.L X) ℂ)
    (E : ω.S X ≃ Fin A.N) (c κ lam : ℂ) {d : ℕ}
    (hm : A.m = c • (ω.ω _ _ μ).submatrix E.symm (pairNumbering ω E).symm)
    (hsep : A.sep = κ • (ω.ω X X Dm).submatrix E.symm E.symm)
    (hμ : μ ∈ K.maps (Fr.prod X X) X) (hμH : μᴴ ∈ K.maps X (Fr.prod X X)) (hD : Dm ∈ K.maps X X)
    (hP : Fr.prodMap Dm Dm ∈ K.maps (Fr.prod X X) (Fr.prod X X))
    (h1 : Dm * μ ∈ K.maps (Fr.prod X X) X) (h2 : Dm * μ * Fr.prodMap Dm Dm ∈ K.maps (Fr.prod X X) X)
    (h3 : Dm * μ * Fr.prodMap Dm Dm * μᴴ ∈ K.maps X X)
    (hrel : Dm * μ * Fr.prodMap Dm Dm * μᴴ * Dm = lam • Dm)
    (hscal : κ * κ * κ * (c * star c) * lam = ((d : ℂ))⁻¹) :
    ∀ (Z : A.EvenBlocks) l, Z.k l = d := by
  have hG := presented_centreG ω μ Dm E c κ lam hm hsep hμ hμH hD hP h1 h2 h3 hrel
  rw [hscal] at hG
  exact blocks_k_of_centreG hsp hG

end Calculus

end SymPlGH.Paper.Section15Steps
