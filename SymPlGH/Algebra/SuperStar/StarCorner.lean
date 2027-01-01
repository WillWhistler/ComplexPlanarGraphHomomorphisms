module

public import SymPlGH.Algebra.SuperStar.StarBlockTypes
public import Mathlib.Analysis.Matrix.Spectrum
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra

/-!
# The corner of a block is a graded-simple finite `*`-superalgebra (Lemma 15.17)

See Lemma 15.17.

* `exists_projection_isometry`: a self-adjoint idempotent matrix `P` is `V Vᴴ` for an isometry `V`
  (its eigenvectors of eigenvalue one).
* `corner`: for an even central self-adjoint projection `z` of `A` and an isometry `V` onto `z A`
  (`V Vᴴ = L_z`), the corner `z A` in the coordinates of `V`: product `Vᴴ m (V ⊗ V)`, unit `Vᴴ z`,
  parity `Vᴴ γ V`, star `Vᴴ st conj(V)`. `V` is a unital, even, star-preserving embedding
  (`corner_mul`, `corner_u`, `corner_γ`, `corner_sstar`), the trace of the corner is the trace of `A`
  through `V`, and the coordinates are orthonormal for its form.
* `corner_gradedSimple`: when `z` is minimal among the even central projections (a block of
  `exists_blocks`), the corner is graded-simple: a graded ideal of the corner is carried by `V` to a
  graded ideal of `A` inside `z A`, which is the range of an even central projection below `z`
  (`gradedIdeal_eq_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix
open scoped BigOperators ComplexOrder Kronecker

/-- **A self-adjoint idempotent matrix is `V Vᴴ` for an isometry `V`.** -/
theorem exists_projection_isometry {D : ℕ} (P : Matrix (Fin D) (Fin D) ℂ) (hP : Pᴴ = P)
    (hPP : P * P = P) : ∃ (k : ℕ) (V : Matrix (Fin D) (Fin k) ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  have hA : P.IsHermitian := hP
  let W : Matrix (Fin D) (Fin D) ℂ := hA.eigenvectorUnitary
  have iso : Wᴴ * W = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have coiso : W * Wᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  let lam : Fin D → ℂ := fun j => (hA.eigenvalues j : ℂ)
  have eig : P * W = W * diagonal lam := by
    ext i j
    rw [mul_diagonal]
    have := congrFun (hA.mulVec_eigenvectorBasis j) i
    simp only [mulVec, dotProduct, Pi.smul_apply, Complex.real_smul] at this
    simp only [Matrix.mul_apply, W, IsHermitian.eigenvectorUnitary_apply, lam]
    rw [this, mul_comm]
  have hPdiag : P = W * diagonal lam * Wᴴ := by
    rw [← eig, Matrix.mul_assoc, coiso, Matrix.mul_one]
  have sq : diagonal lam * diagonal lam = diagonal lam := by
    have e : diagonal lam = Wᴴ * P * W := by
      rw [Matrix.mul_assoc, eig, ← Matrix.mul_assoc, iso, Matrix.one_mul]
    rw [e]
    calc Wᴴ * P * W * (Wᴴ * P * W) = Wᴴ * P * (W * Wᴴ) * P * W := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * P * W := by rw [coiso, Matrix.mul_one, Matrix.mul_assoc Wᴴ P P, hPP]
  have lam01 (j : Fin D) : lam j = 0 ∨ lam j = 1 := by
    have := congrFun (congrFun sq j) j
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at this
    have h : lam j * (lam j - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  let S := {j : Fin D // lam j = 1}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S, Matrix.of fun a b => W a (e b).1, ?_, ?_⟩
  · ext b b'
    have := congrFun (congrFun iso (e b).1) (e b').1
    simp only [Matrix.mul_apply, conjTranspose_apply, of_apply] at this ⊢
    rw [this, Matrix.one_apply, Matrix.one_apply]
    by_cases h : b = b'
    · simp [h]
    · have : (e b).1 ≠ (e b').1 := fun h' => h (e.injective (Subtype.ext h'))
      simp [h, this]
  · ext a a'
    rw [hPdiag, Matrix.mul_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply, of_apply, mul_diagonal]
    have h1 : (∑ b, W a (e b).1 * star (W a' (e b).1)) = ∑ j : S, W a j.1 * star (W a' j.1) :=
      Equiv.sum_comp e (fun j : S => W a j.1 * star (W a' j.1))
    have h2 : (∑ j ∈ Finset.univ.filter (fun j => lam j = 1), W a j * star (W a' j)) =
        ∑ j : S, W a j.1 * star (W a' j.1) :=
      Finset.sum_subtype _ (fun j => by simp) (fun j => W a j * star (W a' j))
    rw [h1, ← h2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lam01 j with h | h <;> simp [h]

/-- Applying the entrywise conjugate of a matrix to the conjugate of a vector gives the conjugate
    of the product. -/
theorem map_star_mulVec_star {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    M.map star *ᵥ star x = star (M *ᵥ x) := by
  funext i; simp [mulVec, dotProduct, star_sum, star_mul']

section Corner

variable {A : FinSuperStarAlgebra} {z : Fin A.N → ℂ} (hz : A.EvenCentral z) (hzz : A.mul z z = z)
  (hzs : A.sstar z = z) {k : ℕ} {V : Matrix (Fin A.N) (Fin k) ℂ} (hV1 : Vᴴ * V = 1)
  (hV2 : V * Vᴴ = A.leftMat z)
include hz hzz hzs hV1 hV2

/-- The corner isometry `V` is injective. -/
theorem corner_inj {a b : Fin k → ℂ} (h : V *ᵥ a = V *ᵥ b) : a = b := by
  have := congrArg (Vᴴ *ᵥ ·) h
  simpa only [mulVec_mulVec, hV1, one_mulVec] using this

/-- The block idempotent `z` acts as the identity on the image of the corner isometry. -/
theorem corner_zV (x : Fin k → ℂ) : A.mul z (V *ᵥ x) = V *ᵥ x := by
  rw [← leftMat_mulVec, ← hV2, mulVec_mulVec, Matrix.mul_assoc, hV1, Matrix.mul_one]

/-- Every element fixed by left multiplication by `z` lies in the image of `V` and is recovered by
    `V V*`. -/
theorem corner_proj {w : Fin A.N → ℂ} (hw : A.mul z w = w) : V *ᵥ (Vᴴ *ᵥ w) = w := by
  rw [mulVec_mulVec, hV2, leftMat_mulVec, hw]

/-- The corner multiplication, pushed back along `V`, is the multiplication of the algebra. -/
theorem corner_mul_eq (x y : Fin k → ℂ) :
    V *ᵥ ((Vᴴ * A.m * (V ⊗ₖ V)) *ᵥ vecTensor x y) = A.mul (V *ᵥ x) (V *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, kron_mulVec_vecTensor]
  exact corner_proj hz hzz hzs hV1 hV2 (by
    change A.mul z (A.mul (V *ᵥ x) (V *ᵥ y)) = A.mul (V *ᵥ x) (V *ᵥ y)
    rw [← mul_assoc', corner_zV hz hzz hzs hV1 hV2])

/-- The corner isometry recovers the block idempotent: `V V* z = z`. -/
theorem corner_u_eq : V *ᵥ (Vᴴ *ᵥ z) = z := corner_proj hz hzz hzs hV1 hV2 hzz

/-- The corner grading, pushed back along `V`, is the grading of the algebra. -/
theorem corner_γ_eq (x : Fin k → ℂ) :
    V *ᵥ ((Vᴴ * A.γ * V) *ᵥ x) = A.γ *ᵥ (V *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine corner_proj hz hzz hzs hV1 hV2 ?_
  have := congrArg (A.γ *ᵥ ·) (corner_zV hz hzz hzs hV1 hV2 x)
  simp only [γ_mul, hz.1] at this
  exact this

/-- The superstar of the corner algebra is the superstar of the ambient algebra transported along
    `V`. -/
theorem corner_st_eq (x : Fin k → ℂ) :
    V *ᵥ ((Vᴴ * A.st * V.map star) *ᵥ star x) = A.sstar (V *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, map_star_mulVec_star]
  refine corner_proj hz hzz hzs hV1 hV2 ?_
  change A.mul z (A.sstar (V *ᵥ x)) = A.sstar (V *ᵥ x)
  conv_rhs => rw [← corner_zV hz hzz hzs hV1 hV2 x]
  rw [sstar_mul, hzs, hz.2]

/-- The corner trace, pushed back along `V`, is the trace of the algebra. -/
theorem corner_τ_eq (w : Fin k → ℂ) : star (Vᴴ *ᵥ z) ⬝ᵥ w = A.τ (V *ᵥ w) := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  change inner z (V *ᵥ w) = star A.u ⬝ᵥ (V *ᵥ w)
  conv_rhs => rw [← corner_zV hz hzz hzs hV1 hV2 w]
  change _ = inner A.u (A.mul z (V *ᵥ w))
  rw [inner_mul_left, hzs, mul_one']

/-- The embedding `V` is an isometry. -/
theorem corner_inner (x y : Fin k → ℂ) : inner (V *ᵥ x) (V *ᵥ y) = inner x y := by
  rw [inner, inner, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hV1, one_mulVec]

/-- **The corner `z A` of an even central self-adjoint projection**, in the coordinates of an
isometry `V` onto it. -/
abbrev corner : FinSuperStarAlgebra where
  N := k
  γ := Vᴴ * A.γ * V
  m := Vᴴ * A.m * (V ⊗ₖ V)
  u := Vᴴ *ᵥ z
  st := Vᴴ * A.st * V.map star
  γ_invol := mat_ext_mulVec fun x => corner_inj hz hzz hzs hV1 hV2 (by
    rw [← mulVec_mulVec, corner_γ_eq hz hzz hzs hV1 hV2, corner_γ_eq hz hzz hzs hV1 hV2, γ_γ,
      one_mulVec])
  γ_herm := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, A.γ_herm,
      Matrix.mul_assoc]
  assoc x y w := corner_inj hz hzz hzs hV1 hV2 (by
    rw [corner_mul_eq hz hzz hzs hV1 hV2, corner_mul_eq hz hzz hzs hV1 hV2,
      corner_mul_eq hz hzz hzs hV1 hV2, corner_mul_eq hz hzz hzs hV1 hV2]
    exact A.assoc _ _ _)
  unit_left x := corner_inj hz hzz hzs hV1 hV2 (by
    rw [corner_mul_eq hz hzz hzs hV1 hV2, corner_u_eq hz hzz hzs hV1 hV2]
    exact corner_zV hz hzz hzs hV1 hV2 x)
  unit_right x := corner_inj hz hzz hzs hV1 hV2 (by
    rw [corner_mul_eq hz hzz hzs hV1 hV2, corner_u_eq hz hzz hzs hV1 hV2]
    rw [hz.2]; exact corner_zV hz hzz hzs hV1 hV2 x)
  even x y := corner_inj hz hzz hzs hV1 hV2 (by
    rw [corner_γ_eq hz hzz hzs hV1 hV2, corner_mul_eq hz hzz hzs hV1 hV2,
      corner_mul_eq hz hzz hzs hV1 hV2, corner_γ_eq hz hzz hzs hV1 hV2,
      corner_γ_eq hz hzz hzs hV1 hV2]
    exact A.even _ _)
  star_mul x y := corner_inj hz hzz hzs hV1 hV2 (by
    rw [corner_st_eq hz hzz hzs hV1 hV2, corner_mul_eq hz hzz hzs hV1 hV2,
      corner_mul_eq hz hzz hzs hV1 hV2, corner_st_eq hz hzz hzs hV1 hV2,
      corner_st_eq hz hzz hzs hV1 hV2]
    exact A.star_mul _ _)
  star_star x := corner_inj hz hzz hzs hV1 hV2 (by
    rw [corner_st_eq hz hzz hzs hV1 hV2, corner_st_eq hz hzz hzs hV1 hV2]
    exact A.star_star _)
  star_even x := corner_inj hz hzz hzs hV1 hV2 (by
    rw [corner_γ_eq hz hzz hzs hV1 hV2, corner_st_eq hz hzz hzs hV1 hV2,
      corner_st_eq hz hzz hzs hV1 hV2, corner_γ_eq hz hzz hzs hV1 hV2]
    exact A.star_even _)
  trace x y := by
    rw [corner_τ_eq hz hzz hzs hV1 hV2, corner_τ_eq hz hzz hzs hV1 hV2,
      corner_mul_eq hz hzz hzs hV1 hV2, corner_mul_eq hz hzz hzs hV1 hV2]
    exact A.trace _ _
  form x y := by
    rw [corner_τ_eq hz hzz hzs hV1 hV2, corner_mul_eq hz hzz hzs hV1 hV2,
      corner_st_eq hz hzz hzs hV1 hV2]
    change A.τ (A.mul (A.sstar (V *ᵥ x)) (V *ᵥ y)) = inner x y
    rw [τ_form, corner_inner hz hzz hzs hV1 hV2]

/-- The corner algebra has dimension `k`. -/
theorem corner_N : (corner hz hzz hzs hV1 hV2).N = k := rfl

/-- `V` carries the product of the corner to the product of `A`. -/
theorem corner_mul (x y : Fin k → ℂ) :
    V *ᵥ (corner hz hzz hzs hV1 hV2).mul x y = A.mul (V *ᵥ x) (V *ᵥ y) :=
  corner_mul_eq hz hzz hzs hV1 hV2 x y

/-- **The corner of a block is graded-simple** (Lemma 15.17). -/
theorem corner_gradedSimple
    (hmin : ∀ e, A.EvenCentral e → A.mul e e = e → A.mul e z = e → e = 0 ∨ e = z) :
    (corner hz hzz hzs hV1 hV2).GradedSimple := by
  intro I hl hr hγI
  let J : Submodule ℂ (Fin A.N → ℂ) := I.map (Matrix.toLin' V)
  have memJ : ∀ w, w ∈ J ↔ ∃ x ∈ I, V *ᵥ x = w := fun w => by
    show w ∈ Submodule.map _ I ↔ _
    rw [Submodule.mem_map]
    constructor <;> rintro ⟨x, hx, h⟩ <;> exact ⟨x, hx, h⟩
  have hzA : ∀ a, A.mul z (A.mul z a) = A.mul z a := fun a => by rw [← mul_assoc', hzz]
  have Jl : ∀ w ∈ J, ∀ a, A.mul a w ∈ J := by
    intro w hw a
    obtain ⟨x, hx, rfl⟩ := (memJ w).mp hw
    refine (memJ _).mpr ⟨(corner hz hzz hzs hV1 hV2).mul (Vᴴ *ᵥ A.mul z a) x,
      hl x hx _, ?_⟩
    rw [corner_mul, corner_proj hz hzz hzs hV1 hV2 (hzA a), ← hz.2 a, mul_assoc',
      corner_zV hz hzz hzs hV1 hV2]
  have Jr : ∀ w ∈ J, ∀ a, A.mul w a ∈ J := by
    intro w hw a
    obtain ⟨x, hx, rfl⟩ := (memJ w).mp hw
    refine (memJ _).mpr ⟨(corner hz hzz hzs hV1 hV2).mul x (Vᴴ *ᵥ A.mul z a),
      hr x hx _, ?_⟩
    rw [corner_mul, corner_proj hz hzz hzs hV1 hV2 (hzA a), ← mul_assoc', hz.2,
      corner_zV hz hzz hzs hV1 hV2]
  have Jγ : ∀ w ∈ J, A.γ *ᵥ w ∈ J := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := (memJ w).mp hw
    exact (memJ _).mpr ⟨_, hγI x hx, corner_γ_eq hz hzz hzs hV1 hV2 x⟩
  obtain ⟨p, hpc, hpp, hpJ⟩ := gradedIdeal_eq_range J Jl Jr Jγ
  have hpz : A.mul p z = p := by
    obtain ⟨x₀, -, hx₀⟩ := (memJ p).mp ((hpJ p).mpr hpp)
    rw [← hpc.2 z, ← hx₀]
    exact corner_zV hz hzz hzs hV1 hV2 x₀
  rcases hmin p hpc hpp hpz with h0 | hz'
  · left
    rw [eq_bot_iff]
    intro x hx
    have hVx : V *ᵥ x ∈ J := (memJ _).mpr ⟨x, hx, rfl⟩
    rw [hpJ, h0, zero_mul] at hVx
    rw [Submodule.mem_bot]
    exact corner_inj hz hzz hzs hV1 hV2 (by rw [← hVx, mulVec_zero])
  · right
    rw [eq_top_iff]
    intro x _
    have hVx : V *ᵥ x ∈ J := by
      rw [hpJ, hz']; exact corner_zV hz hzz hzs hV1 hV2 x
    obtain ⟨x', hx', he⟩ := (memJ _).mp hVx
    rw [← corner_inj hz hzz hzs hV1 hV2 he]
    exact hx'

end Corner

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
