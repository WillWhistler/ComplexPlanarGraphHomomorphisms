module

public import SymPlGH.Algebra.SuperStar.CentreColumn
public import SymPlGH.Evaluation.Symmetric.CentreCopyPoints

/-!
# Section 17.6, Lemma 17.21: the inner product of a summand

A finite `*`-superalgebra `A` (`FinSuperStarAlgebra`) carries the inner product of its coordinates, which is
`⟨x, y⟩ = τ(x* y)` for the counit `τ = ⟨u, ·⟩`. Its product is **special** when it is a coisometry, `m mᴴ = 1`; the
coordinate algebra of the strand at a face label is special (`coordAlgebra_special`).

A **summand of `A` that is the algebra of all matrices of a space of dimension `s`** is given by a linear map
`X ↦ c (X)` from the `s × s` matrices into `A` (`c : Matrix (Fin A.N) (Fin s × Fin s) ℂ`, applied to the
coordinates of `X`) that is injective, multiplicative and compatible with the adjoints, whose unit `z = c(1)` is
central, and whose range is `z A`.

* `MatrixSummand.τ_eq`: for a special `A`, `τ(c(X)) = s · tr X`; the proof reads `τ(x)` as the trace of the left
  multiplication by `x` (`trace_leftMat`), which on `z A ≅ End(ℂ^s)` is `X ⊗ 1`, of trace `s · tr X`;
* `MatrixSummand.inner_eq`: hence the inner product of the summand is `⟨c(X), c(Y)⟩ = s · tr(X* Y)`;
* `MatrixSummand.inner_unit_eq`: and the unit `u` of `A` has `⟨u, c(X)⟩ = s · tr X`;
* `coordAlgebra_summand_inner`, `coordAlgebra_summand_unit`: the same for the coordinate algebra of a special dagger
  Frobenius product (`coordAlgebra`), the algebra of Lemma 17.19 (`exists_blockDim_pos`), one for all face labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped Kronecker

/-- **A summand of a finite `*`-superalgebra that is the algebra of all `s × s` matrices**: an injective,
multiplicative, adjoint-preserving linear map from the matrices, with central unit `z = c(1)` and range `z A`. -/
structure MatrixSummand (A : FinSuperStarAlgebra) (s : ℕ) where
  c : Matrix (Fin A.N) (Fin s × Fin s) ℂ
  inj : Function.Injective (Matrix.toLin' c)
  mul : ∀ X Z : Matrix (Fin s) (Fin s) ℂ, A.mul (c *ᵥ matCoords X) (c *ᵥ matCoords Z) = c *ᵥ matCoords (X * Z)
  star : ∀ X : Matrix (Fin s) (Fin s) ℂ, A.sstar (c *ᵥ matCoords X) = c *ᵥ matCoords Xᴴ
  central : A.Central (c *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ))
  range : ∀ y, ∃ w, A.mul (c *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ)) y = c *ᵥ w

namespace MatrixSummand

variable {A : FinSuperStarAlgebra} {s : ℕ} (S : MatrixSummand A s)

/-- The coordinates of the matrix of a coordinate vector. -/
theorem matCoords_of (w : Fin s × Fin s → ℂ) : matCoords (Matrix.of fun a b => w (a, b)) = w := rfl

/-- `X ⊗ 1` on the coordinates of a matrix `W` is the coordinates of `X W`. -/
theorem kron_one_mulVec_matCoords (X W : Matrix (Fin s) (Fin s) ℂ) :
    (X ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) *ᵥ matCoords W = matCoords (X * W) := by
  funext ⟨a, b⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, matCoords, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single b (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

/-- **The left multiplication by `c(X)` acts on the summand as `X ⊗ 1`.** -/
theorem mul_c_mulVec (X : Matrix (Fin s) (Fin s) ℂ) (w : Fin s × Fin s → ℂ) :
    S.c *ᵥ ((X ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) *ᵥ w) = A.mul (S.c *ᵥ matCoords X) (S.c *ᵥ w) := by
  rw [← matCoords_of w, kron_one_mulVec_matCoords, S.mul]

/-- **The counit on the summand is `s` times the trace** for a special algebra. -/
theorem τ_eq (hsp : A.m * A.mᴴ = 1) (X : Matrix (Fin s) (Fin s) ℂ) :
    A.τ (S.c *ᵥ matCoords X) = (s : ℂ) * X.trace := by
  set z := S.c *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ) with hz
  set x := S.c *ᵥ matCoords X with hx
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' S.c)
    (LinearMap.ker_eq_bot.mpr S.inj)
  have hgc : ∀ w, g (S.c *ᵥ w) = w := fun w => by
    have := LinearMap.congr_fun hg w
    simpa only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.id_apply] using this
  let π : (Fin A.N → ℂ) →ₗ[ℂ] (Fin s × Fin s → ℂ) := g ∘ₗ mulLeft (A := A) z
  have hπ : ∀ y, S.c *ᵥ π y = A.mul z y := fun y => by
    obtain ⟨w, hw⟩ := S.range y
    change S.c *ᵥ g (A.mul z y) = A.mul z y
    rw [hw, hgc]
  have hxz : A.mul x z = x := by rw [hx, hz, S.mul, Matrix.mul_one]
  have hzc : ∀ w, A.mul z (S.c *ᵥ w) = S.c *ᵥ w := fun w => by
    rw [← matCoords_of w, hz, S.mul, Matrix.one_mul]
  have hfac : mulLeft (A := A) x =
      Matrix.toLin' S.c ∘ₗ (Matrix.toLin' (X ⊗ₖ (1 : Matrix (Fin s) (Fin s) ℂ)) ∘ₗ π) := by
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply]
    change A.mul x y = _
    rw [S.mul_c_mulVec, hπ, ← mul_assoc', hxz]
  have hid : π ∘ₗ Matrix.toLin' S.c = LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, Matrix.toLin'_apply, LinearMap.id_apply]
    change g (A.mul z (S.c *ᵥ w)) = w
    rw [hzc, hgc]
  rw [← trace_leftMat hsp]
  change (LinearMap.toMatrix' (mulLeft (A := A) x)).trace = _
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix', hfac, LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    hid, LinearMap.comp_id, Matrix.trace_toLin'_eq, Matrix.trace_kronecker, Matrix.trace_one,
    Fintype.card_fin, mul_comm]

/-- **The inner product of the summand is `s · tr(X* Y)`** for a special algebra. -/
theorem inner_eq (hsp : A.m * A.mᴴ = 1) (X Y : Matrix (Fin s) (Fin s) ℂ) :
    inner (S.c *ᵥ matCoords X) (S.c *ᵥ matCoords Y) = (s : ℂ) * (Xᴴ * Y).trace := by
  rw [inner_eq_τ, S.star, S.mul, S.τ_eq hsp]

/-- **The unit pairs with the summand as `s` times the trace** for a special algebra. -/
theorem inner_unit_eq (hsp : A.m * A.mᴴ = 1) (X : Matrix (Fin s) (Fin s) ℂ) :
    inner A.u (S.c *ᵥ matCoords X) = (s : ℂ) * X.trace :=
  S.τ_eq hsp X

end MatrixSummand

/-- **The inner product of a matrix summand of the coordinate algebra is `s · tr(X* Y)`** (the algebra of Lemma 17.19,
whose product is special). -/
theorem coordAlgebra_summand_inner {k : ℕ} {M : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
    (laws : SymPlGH.CopyPartition.SpecialDaggerFrobeniusMatrix M (SymPlGH.Algebra.SuperStar.colOf ev) 1)
    (hn : star ev ⬝ᵥ ev = k) {s : ℕ} (S : MatrixSummand (SymPlGH.Evaluation.Symmetric.coordAlgebra laws hn) s)
    (X Y : Matrix (Fin s) (Fin s) ℂ) :
    inner (S.c *ᵥ matCoords X) (S.c *ᵥ matCoords Y) = (s : ℂ) * (Xᴴ * Y).trace :=
  S.inner_eq (SymPlGH.Evaluation.Symmetric.coordAlgebra_special laws hn) X Y

/-- **The unit of the coordinate algebra pairs with a matrix summand as `s` times the trace.** -/
theorem coordAlgebra_summand_unit {k : ℕ} {M : Matrix (Fin k) (Fin k × Fin k) ℂ} {ev : Fin k → ℂ}
    (laws : SymPlGH.CopyPartition.SpecialDaggerFrobeniusMatrix M (SymPlGH.Algebra.SuperStar.colOf ev) 1)
    (hn : star ev ⬝ᵥ ev = k) {s : ℕ} (S : MatrixSummand (SymPlGH.Evaluation.Symmetric.coordAlgebra laws hn) s)
    (X : Matrix (Fin s) (Fin s) ℂ) :
    inner (SymPlGH.Evaluation.Symmetric.coordAlgebra laws hn).u (S.c *ᵥ matCoords X) = (s : ℂ) * X.trace :=
  S.inner_unit_eq (SymPlGH.Evaluation.Symmetric.coordAlgebra_special laws hn) X

/-! ## The structure is satisfiable: the scalars -/

/-- **The scalars as a finite `*`-superalgebra**: `ℂ`, with the trivial parity. -/
abbrev scalarAlgebra : FinSuperStarAlgebra where
  N := 1
  γ := 1
  m := Matrix.of fun _ _ => 1
  u := fun _ => 1
  st := Matrix.of fun _ _ => 1
  γ_invol := Matrix.one_mul 1
  γ_herm := conjTranspose_one
  assoc x y z := by
    funext i
    simp [mulVec, dotProduct, vecTensor, Fintype.sum_prod_type, mul_assoc]
  unit_left x := by
    funext i
    fin_cases i
    simp [mulVec, dotProduct, vecTensor, Fintype.sum_prod_type]
  unit_right x := by
    funext i
    fin_cases i
    simp [mulVec, dotProduct, vecTensor, Fintype.sum_prod_type]
  even x y := by simp only [Matrix.one_mulVec]
  star_mul x y := by
    funext i
    fin_cases i
    simp [mulVec, dotProduct, vecTensor, Fintype.sum_prod_type, mul_comm]
  star_star x := by
    funext i
    fin_cases i
    simp [mulVec, dotProduct]
  star_even x := by simp only [Matrix.one_mulVec]
  trace x y := by
    simp [mulVec, dotProduct, vecTensor, Fintype.sum_prod_type, mul_comm]
  form x y := by
    simp [mulVec, dotProduct, vecTensor, Fintype.sum_prod_type]

theorem scalarAlgebra_special : scalarAlgebra.m * scalarAlgebra.mᴴ = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- **The scalars are a matrix summand of themselves**, of size one. -/
def scalarSummand : MatrixSummand scalarAlgebra 1 where
  c := Matrix.of fun _ _ => 1
  inj := by
    intro v w h
    have := congrFun h ⟨0, Nat.one_pos⟩
    simp only [Matrix.toLin'_apply, mulVec, dotProduct, Matrix.of_apply, one_mul, Fintype.sum_prod_type,
      Fin.sum_univ_one] at this
    funext ij
    obtain ⟨i, j⟩ := ij
    fin_cases i; fin_cases j
    exact this
  mul X Z := by
    funext i
    fin_cases i
    simp [FinSuperStarAlgebra.mul, scalarAlgebra, mulVec, dotProduct, vecTensor, Fintype.sum_prod_type, matCoords,
      Matrix.mul_apply]
  star X := by
    funext i
    fin_cases i
    simp [FinSuperStarAlgebra.sstar, scalarAlgebra, mulVec, dotProduct, Fintype.sum_prod_type, matCoords]
  central y := by
    funext i
    fin_cases i
    simp [FinSuperStarAlgebra.mul, scalarAlgebra, mulVec, dotProduct, vecTensor, Fintype.sum_prod_type, mul_comm]
  range y := ⟨fun _ => y ⟨0, Nat.one_pos⟩, by
    funext i
    fin_cases i
    simp [FinSuperStarAlgebra.mul, scalarAlgebra, mulVec, dotProduct, vecTensor, Fintype.sum_prod_type, matCoords]⟩

/-- **Non-vacuity**: the scalars are special and have a matrix summand, whose inner product is `1 · tr(x* y)`. -/
theorem scalarSummand_inner (X Y : Matrix (Fin 1) (Fin 1) ℂ) :
    inner (scalarSummand.c *ᵥ matCoords X) (scalarSummand.c *ᵥ matCoords Y) = (1 : ℂ) * (Xᴴ * Y).trace := by
  have h := scalarSummand.inner_eq scalarAlgebra_special X Y
  simpa using h

end SymPlGH.Paper.Section17
