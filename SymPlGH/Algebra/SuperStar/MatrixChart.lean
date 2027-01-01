module

public import SymPlGH.Algebra.Super.Classification
public import SymPlGH.Algebra.SuperStar.StarBlocks
public import SymPlGH.Algebra.SuperStar.Homogeneous
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra
public import SymPlGH.Algebra.SuperStar.Rescale
public import SymPlGH.Algebra.SuperStar.Regular
public import SymPlGH.Evaluation.Odd.Matching.Types

/-!
# A graded-simple standard superalgebra of square dimension is a matrix superalgebra

Section 15 (`H_Y` is a matrix superalgebra `End(S_Y)` with `dim S_Y = d_B`, and the blocks have one type,
`n^2 = 2 n'^2` having no solution), Lemma 15.21 (the two types of graded-simple
algebras), Section 15 (the chart of the algebra of a piece).

Let `A` be a graded-simple finite `*`-superalgebra with the standard trace (`τ(1)² = dim A`) and
`dim A = s²`, `s > 0`. Then there are parities `par` of `ℂ^s` and a unitary `c` from the matrix units
`E_{ab}` of `End(ℂ^s)` to the coordinates of `A` carrying the matrix product, the identity and
`X ↦ Γ X Γ` (`Γ` the diagonal of the signs of `par`) to the product, the unit and the parity of `A`
(`exists_matrixChart`).

The proof reads the left regular representation of `A` in a homogeneous orthonormal basis as a graded
`*`-subalgebra of `End(ℂ^{s²})` (`imageSub`), graded-simple with `A` (`imageSub_gradedSimple`), and applies
the graded classification (`graded_classification`). The queer case `M_k ⊗_gr Cl_1` has dimension `2 k²`,
which is not a square (`Matching.sq_ne_two_mul_sq`). In the matrix case `End(ℂ^{p|q}) ⊗ 1_m` the image has dimension
`(p + q)²`, so `p + q = s`; the inverse of the representation on the model is a graded `*`-isomorphism
`End(ℂ^s) → A`. The trace of `A` pulled back to `End(ℂ^s)` is a trace with value `s` at the identity
(`trace_functional_eq`), hence the matrix trace, so the isomorphism is unitary for the two trace forms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix FinSuperStarAlgebra
open SymPlGH.Algebra.Super (GradedStarSub GradedSimple gradingOp graded_classification matrixModel
  queerModel sgn sgn_add gradingOp_mul_self)
open scoped Kronecker

/-! ### Traces on a full matrix algebra -/

/-- **A trace on `End(ℂ^s)` is a multiple of the matrix trace**: `s f(X) = f(1) Tr X`. -/
theorem trace_functional_eq {s : ℕ} (f : Matrix (Fin s) (Fin s) ℂ →ₗ[ℂ] ℂ)
    (hf : ∀ X Y, f (X * Y) = f (Y * X)) (X : Matrix (Fin s) (Fin s) ℂ) :
    (s : ℂ) * f X = f 1 * X.trace := by
  have hdiag : ∀ i k : Fin s, f (single i i 1) = f (single k k 1) := by
    intro i k
    have h1 : single i i (1 : ℂ) = single i k 1 * single k i 1 := by rw [single_mul_single_same, mul_one]
    have h2 : single k k (1 : ℂ) = single k i 1 * single i k 1 := by rw [single_mul_single_same, mul_one]
    rw [h1, h2, hf]
  have hoff : ∀ i j : Fin s, i ≠ j → f (single i j 1) = 0 := by
    intro i j hij
    have h1 : single i j (1 : ℂ) = single i i 1 * single i j 1 := by rw [single_mul_single_same, mul_one]
    rw [h1, hf]
    simp [Ne.symm hij]
  have hsm : ∀ (i j : Fin s) (c : ℂ), single i j c = c • single i j (1 : ℂ) := by
    intro i j c; rw [smul_single, smul_eq_mul, mul_one]
  have hX : ∀ Y : Matrix (Fin s) (Fin s) ℂ, f Y = ∑ i, Y i i * f (single i i 1) := by
    intro Y
    conv_lhs => rw [matrix_eq_sum_single Y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_eq_single i]
    · rw [hsm, map_smul, smul_eq_mul]
    · intro j _ hj
      rw [hsm, map_smul, hoff i j (Ne.symm hj), smul_zero]
    · simp
  have h1 : f 1 = ∑ k, f (single k k 1) := by
    rw [hX]; exact Finset.sum_congr rfl fun k _ => by simp
  have h2 : ∀ k : Fin s, f (single k k 1) * X.trace = ∑ i, X i i * f (single i i 1) := by
    intro k
    rw [Matrix.trace, mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [diag_apply, hdiag i k]
  rw [h1, hX X, Finset.sum_mul, Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Faithful even star representations -/

variable {A : FinSuperStarAlgebra}

/-- A faithful, unital, multiplicative, star-preserving representation of `A` on `ℂ^n`, even for the
grading operator `G`. -/
structure EvenRep (A : FinSuperStarAlgebra) {n : Type} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℂ) (L : (Fin A.N → ℂ) →ₗ[ℂ] Matrix n n ℂ) : Prop where
  inj : Function.Injective L
  mul : ∀ x y, L (A.mul x y) = L x * L y
  one : L A.u = 1
  star : ∀ x, L (A.sstar x) = (L x)ᴴ
  even : ∀ x, G * L x * G = L (A.γ *ᵥ x)

/-- **The left regular representation** is an even representation for the parity of `A`. -/
theorem evenRep_leftMat (A : FinSuperStarAlgebra) : EvenRep A A.γ A.leftMat where
  inj := leftMat_injective
  mul := leftMat_mul
  one := leftMat_u
  star := leftMat_star
  even := (regular A).left_even

/-- A representation conjugated by a unitary. -/
def conjRep {n n' : Type} [Fintype n] [Fintype n'] (V : Matrix n n' ℂ)
    (L : (Fin A.N → ℂ) →ₗ[ℂ] Matrix n n ℂ) : (Fin A.N → ℂ) →ₗ[ℂ] Matrix n' n' ℂ where
  toFun x := Vᴴ * L x * V
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- The conjugated representation applied to `x` is the conjugate of the representation of `x` by
    `V`. -/
theorem conjRep_apply {n n' : Type} [Fintype n] [Fintype n'] (V : Matrix n n' ℂ)
    (L : (Fin A.N → ℂ) →ₗ[ℂ] Matrix n n ℂ) (x : Fin A.N → ℂ) : conjRep V L x = Vᴴ * L x * V := rfl

/-- **Conjugating by a unitary that intertwines the gradings keeps an even representation.** -/
theorem EvenRep.conj {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {G : Matrix n n ℂ} {G' : Matrix n' n' ℂ} {L : (Fin A.N → ℂ) →ₗ[ℂ] Matrix n n ℂ}
    (h : EvenRep A G L) (V : Matrix n n' ℂ) (Viso : Vᴴ * V = 1) (Vco : V * Vᴴ = 1)
    (hG : G * V = V * G') : EvenRep A G' (conjRep V L) where
  inj x y hxy := by
    apply h.inj
    have := congrArg (fun M => V * M * Vᴴ) hxy
    simp only [conjRep_apply, ← Matrix.mul_assoc, Vco, Matrix.one_mul] at this
    simpa only [Matrix.mul_assoc, Vco, Matrix.mul_one] using this
  mul x y := by
    simp only [conjRep_apply, h.mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, Vco, Matrix.one_mul]
  one := by rw [conjRep_apply, h.one, Matrix.mul_one, Viso]
  star x := by
    rw [conjRep_apply, conjRep_apply, h.star, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  even x := by
    have hG' : Vᴴ * G = G' * Vᴴ := by
      have := congrArg (fun M => Vᴴ * M * Vᴴ) hG
      simp only [Matrix.mul_assoc] at this
      rwa [Vco, Matrix.mul_one, ← Matrix.mul_assoc Vᴴ V, Viso, Matrix.one_mul] at this
    rw [conjRep_apply, conjRep_apply, ← h.even]
    calc G' * (Vᴴ * L x * V) * G' = (G' * Vᴴ) * L x * (V * G') := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * (G * L x * G) * V := by rw [← hG', ← hG]; simp only [Matrix.mul_assoc]

/-- A unitary whose nonzero entries join basis vectors of equal parity intertwines the gradings. -/
theorem gradingOp_mul_of_hom {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (W : Matrix n n' ℂ) (par : n → ZMod 2) (par' : n' → ZMod 2)
    (h : ∀ i j, W i j ≠ 0 → par i = par' j) : gradingOp par * W = W * gradingOp par' := by
  ext i j
  rw [gradingOp, gradingOp, diagonal_mul, mul_diagonal]
  by_cases hW : W i j = 0
  · simp [hW]
  · rw [h i j hW, mul_comm]

/-- **The image of an even representation** as a graded `*`-subalgebra. -/
def imageSub {n : Type} [Fintype n] [DecidableEq n] (par : n → ZMod 2)
    {L : (Fin A.N → ℂ) →ₗ[ℂ] Matrix n n ℂ} (h : EvenRep A (gradingOp par) L) : GradedStarSub par where
  carrier :=
    { carrier := Set.range L
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨A.mul x y, h.mul x y⟩
      one_mem' := ⟨A.u, h.one⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add L x y⟩
      zero_mem' := ⟨0, map_zero L⟩
      algebraMap_mem' := fun c => ⟨c • A.u, by rw [map_smul, h.one, Algebra.algebraMap_eq_smul_one]⟩ }
  star_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.sstar x, h.star x⟩
  graded_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.γ *ᵥ x, (h.even x).symm⟩

/-- The carrier of the image subalgebra of an even representation `L` is the range of `L`. -/
theorem imageSub_carrier {n : Type} [Fintype n] [DecidableEq n] (par : n → ZMod 2)
    {L : (Fin A.N → ℂ) →ₗ[ℂ] Matrix n n ℂ} (h : EvenRep A (gradingOp par) L) :
    ((imageSub par h).carrier : Set (Matrix n n ℂ)) = Set.range L := rfl

/-- **The image of a graded-simple algebra is graded-simple**: its graded centre is the image of the
supercentre, which is the scalars. -/
theorem imageSub_gradedSimple (hA : A.GradedSimple) {n : Type} [Fintype n] [DecidableEq n]
    (par : n → ZMod 2) {L : (Fin A.N → ℂ) →ₗ[ℂ] Matrix n n ℂ} (h : EvenRep A (gradingOp par) L) :
    GradedSimple (imageSub par h) := by
  have hneg : ∀ y, A.γ *ᵥ y = -y → gradingOp par * L y * gradingOp par = -L y := by
    intro y hy; rw [h.even, hy, map_neg]
  rintro _ ⟨t, rfl⟩ hz
  obtain ⟨c, hc⟩ := eq_smul_unit_of_supercentral hA (t := t)
    (fun y hy => h.inj (by
      rw [h.mul, h.mul]
      exact (Super.Supercommutes.comm_of_even (hz (L y) ⟨y, rfl⟩) (by rw [h.even, hy])).symm))
    (fun y hy => h.inj (by
      rw [h.mul, h.mul, ← h.even]
      exact Super.Supercommutes.odd_left (hz (L y) ⟨y, rfl⟩) (hneg y hy)))
  exact ⟨c, by rw [hc, map_smul, h.one]⟩

/-! ### The two models -/

/-- The matrix model `y ↦ y ⊗ 1_m`. -/
def krOne (P : Type) [Fintype P] [DecidableEq P] (m : ℕ) :
    Matrix P P ℂ →ₗ[ℂ] Matrix (P × Fin m) (P × Fin m) ℂ where
  toFun y := y ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  map_add' y z := add_kronecker _ _ _
  map_smul' c y := by rw [smul_kronecker]; rfl

/-- The map `krOne P m` sends `y` to the Kronecker product `y ⊗ 1_m`. -/
theorem krOne_apply (P : Type) [Fintype P] [DecidableEq P] (m : ℕ) (y : Matrix P P ℂ) :
    krOne P m y = y ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := rfl

/-- For `m > 0`, the map `y ↦ y ⊗ 1_m` is injective. -/
theorem krOne_injective (P : Type) [Fintype P] [DecidableEq P] {m : ℕ} (hm : 0 < m) :
    Function.Injective (krOne P m) := by
  intro y z h
  ext i j
  have := congrFun (congrFun h (i, ⟨0, hm⟩)) (j, ⟨0, hm⟩)
  simpa [krOne_apply, kroneckerMap_apply] using this

/-- The queer model `(y, z) ↦ (y ⊗ 1 + z ⊗ σ_x) ⊗ 1_m`. -/
def queerMap (k m : ℕ) : (Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ) →ₗ[ℂ]
    Matrix ((Fin k × Fin 2) × Fin m) ((Fin k × Fin 2) × Fin m) ℂ where
  toFun yz := (yz.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + yz.2 ⊗ₖ !![0, 1; 1, 0]) ⊗ₖ
    (1 : Matrix (Fin m) (Fin m) ℂ)
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, add_kronecker]
    abel
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_kronecker, RingHom.id_apply]
    rw [← smul_add, smul_kronecker]

/-- The queer embedding of size `m > 0` is injective. -/
theorem queerMap_injective (k : ℕ) {m : ℕ} (hm : 0 < m) : Function.Injective (queerMap k m) := by
  rintro ⟨y, z⟩ ⟨y', z'⟩ h
  have e : ∀ (i j : Fin k) (a b : Fin 2), (queerMap k m (y, z)) ((i, a), ⟨0, hm⟩) ((j, b), ⟨0, hm⟩) =
      y i j * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b + z i j * !![(0 : ℂ), 1; 1, 0] a b := by
    intro i j a b
    simp [queerMap, kroneckerMap_apply]
  have e' : ∀ (i j : Fin k) (a b : Fin 2), (queerMap k m (y', z')) ((i, a), ⟨0, hm⟩) ((j, b), ⟨0, hm⟩) =
      y' i j * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b + z' i j * !![(0 : ℂ), 1; 1, 0] a b := by
    intro i j a b
    simp [queerMap, kroneckerMap_apply]
  have h00 : ∀ i j, y i j = y' i j := by
    intro i j
    have := congrFun (congrFun h ((i, 0), ⟨0, hm⟩)) ((j, 0), ⟨0, hm⟩)
    rw [e, e'] at this
    simpa using this
  have h01 : ∀ i j, z i j = z' i j := by
    intro i j
    have := congrFun (congrFun h ((i, 0), ⟨0, hm⟩)) ((j, 1), ⟨0, hm⟩)
    rw [e, e'] at this
    simpa using this
  exact Prod.ext (Matrix.ext h00) (Matrix.ext h01)

/-! ### The chart in the matrix case -/

/-- The coordinates `X_{ab}` of a matrix. -/
def matCoords {s : ℕ} (X : Matrix (Fin s) (Fin s) ℂ) : Fin s × Fin s → ℂ := fun ab => X ab.1 ab.2

/-- **A unitary chart of `A` as the matrix superalgebra `End(ℂ^s)`** with the parities `par` of the
basis of `ℂ^s`: the columns are the images of the matrix units, and the matrix product, the identity
and `X ↦ Γ X Γ` go to the product, the unit and the parity of `A`. -/
structure MatrixChart (A : FinSuperStarAlgebra) (s : ℕ) (par : Fin s → ZMod 2) where
  c : Matrix (Fin A.N) (Fin s × Fin s) ℂ
  iso : cᴴ * c = 1
  coiso : c * cᴴ = 1
  mul : ∀ X Z : Matrix (Fin s) (Fin s) ℂ,
    A.mul (c *ᵥ matCoords X) (c *ᵥ matCoords Z) = c *ᵥ matCoords (X * Z)
  unit : c *ᵥ matCoords (1 : Matrix (Fin s) (Fin s) ℂ) = A.u
  parity : ∀ M : Matrix (Fin s) (Fin s) ℂ,
    A.γ *ᵥ (c *ᵥ matCoords M) = c *ᵥ matCoords (gradingOp par * M * gradingOp par)

/-- The trace of a standard algebra at its unit is the square root of its dimension. -/
theorem τ_u_of_standard (hstd : A.Standard) {s : ℕ} (hN : A.N = s ^ 2) : A.τ A.u = s := by
  have h := hstd
  rw [FinSuperStarAlgebra.Standard, τ_u_eq] at h
  have hN' : ((A.N : ℕ) : ℂ) = ((s : ℝ) : ℂ) ^ 2 := by rw [hN]; push_cast; ring
  rw [hN'] at h
  have hr : (∑ i, ‖A.u i‖ ^ 2) ^ 2 = (s : ℝ) ^ 2 := by exact_mod_cast h
  have hnn : (0 : ℝ) ≤ ∑ i, ‖A.u i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [τ_u_eq, (pow_left_inj₀ hnn (Nat.cast_nonneg s) two_ne_zero).mp hr]
  simp

/-- **The chart in the matrix case.** An even representation of a standard `A` of dimension `s²` with
range the matrix model `End(ℂ^P) ⊗ 1_m` gives a unitary matrix chart of `A`. -/
theorem exists_matrixChart_of_model (hstd : A.Standard) {s : ℕ} (hs : 0 < s) (hN : A.N = s ^ 2)
    {P : Type} [Fintype P] [DecidableEq P] (parP : P → ZMod 2) {m : ℕ} (hm : 0 < m)
    (parM : Fin m → ZMod 2) {Lm : (Fin A.N → ℂ) →ₗ[ℂ] Matrix (P × Fin m) (P × Fin m) ℂ}
    (h : EvenRep A (gradingOp parP ⊗ₖ gradingOp parM) Lm)
    (hR : LinearMap.range Lm = LinearMap.range (krOne P m)) :
    ∃ par : Fin s → ZMod 2, Nonempty (MatrixChart A s par) := by
  have hk := krOne_injective P hm
  let Φ : Matrix P P ℂ ≃ₗ[ℂ] (Fin A.N → ℂ) := (LinearEquiv.ofInjective _ hk).trans
    ((LinearEquiv.ofEq _ _ hR.symm).trans (LinearEquiv.ofInjective _ h.inj).symm)
  have hΦ : ∀ y, Lm (Φ y) = krOne P m y := by
    intro y
    exact congrArg Subtype.val ((LinearEquiv.ofInjective Lm h.inj).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hR.symm) ((LinearEquiv.ofInjective _ hk) y)))
  have hcard : Fintype.card P = s := by
    have h1 := Φ.finrank_eq
    rw [Module.finrank_matrix, Module.finrank_fin_fun, Module.finrank_self, mul_one, hN, sq] at h1
    exact Nat.mul_self_inj.mp h1
  let e : P ≃ Fin s := Fintype.equivFinOfCardEq hcard
  let par : Fin s → ZMod 2 := fun i => parP (e.symm i)
  let ΦS : Matrix (Fin s) (Fin s) ℂ ≃ₗ[ℂ] (Fin A.N → ℂ) := (reindexLinearEquiv ℂ ℂ e.symm e.symm).trans Φ
  have hS : ∀ X, Lm (ΦS X) = krOne P m (X.submatrix e e) := by
    intro X
    exact hΦ _
  have mulS : ∀ X Z, A.mul (ΦS X) (ΦS Z) = ΦS (X * Z) := by
    intro X Z
    apply h.inj
    rw [h.mul, hS, hS, hS, krOne_apply, krOne_apply, krOne_apply, ← mul_kronecker_mul, Matrix.mul_one,
      submatrix_mul_equiv]
  have unitS : ΦS 1 = A.u := by
    apply h.inj
    rw [hS, h.one, krOne_apply, submatrix_one_equiv, one_kronecker_one]
  have starS : ∀ X, A.sstar (ΦS X) = ΦS Xᴴ := by
    intro X
    apply h.inj
    rw [h.star, hS, hS, krOne_apply, krOne_apply, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_submatrix]
  have parS : ∀ X, A.γ *ᵥ ΦS X = ΦS (gradingOp par * X * gradingOp par) := by
    intro X
    apply h.inj
    have hG : (gradingOp par).submatrix e e = gradingOp parP := by
      rw [gradingOp, submatrix_diagonal_equiv, gradingOp]
      congr 1
      funext i
      simp [par]
    rw [← h.even, hS, hS, krOne_apply, krOne_apply, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, gradingOp_mul_self, ← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e, hG]
  let fL : Matrix (Fin s) (Fin s) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => A.τ (ΦS X)
      map_add' := fun X Z => by rw [map_add, τ_add]
      map_smul' := fun c X => by rw [map_smul, τ_smul]; rfl }
  have fL_apply : ∀ X, fL X = A.τ (ΦS X) := fun _ => rfl
  have fL_trace : ∀ X, fL X = X.trace := by
    intro X
    have h1 := trace_functional_eq fL (fun X Y => by
      rw [fL_apply, fL_apply, ← mulS, ← mulS, τ_mul_comm]) X
    rw [fL_apply 1, unitS, τ_u_of_standard hstd hN] at h1
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    exact mul_left_cancel₀ hs0 h1
  have innerS : ∀ X Z, FinSuperStarAlgebra.inner (ΦS X) (ΦS Z) = (Xᴴ * Z).trace := by
    intro X Z
    rw [inner_eq_τ, starS, mulS, ← fL_apply, fL_trace]
  let c : Matrix (Fin A.N) (Fin s × Fin s) ℂ := Matrix.of fun k ab => ΦS (single ab.1 ab.2 1) k
  have hc : ∀ X, c *ᵥ matCoords X = ΦS X := by
    intro X
    have hX : ΦS X = ∑ ab : Fin s × Fin s, X ab.1 ab.2 • ΦS (single ab.1 ab.2 1) := by
      conv_lhs => rw [matrix_eq_sum_single X]
      rw [map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_smul, smul_single, smul_eq_mul, mul_one]
    rw [hX]
    funext k
    simp only [mulVec, dotProduct, c, of_apply, matCoords, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have iso : cᴴ * c = 1 := by
    ext ab cd
    have h1 : (cᴴ * c) ab cd = FinSuperStarAlgebra.inner (ΦS (single ab.1 ab.2 1))
        (ΦS (single cd.1 cd.2 1)) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, FinSuperStarAlgebra.inner, dotProduct, Pi.star_apply, c,
        of_apply]
    rw [h1, innerS]
    obtain ⟨a, b⟩ := ab
    obtain ⟨c', d⟩ := cd
    simp only [conjTranspose_single, star_one, Matrix.one_apply, Prod.mk.injEq]
    by_cases hac : a = c'
    · subst hac
      rw [single_mul_single_same, mul_one]
      by_cases hbd : b = d
      · subst hbd; simp
      · simp [Matrix.trace, hbd]
    · simp [hac]
  have coiso : c * cᴴ = 1 := by
    have e' : (Fin s × Fin s) ≃ Fin A.N := finProdFinEquiv.trans (finCongr (by rw [hN, sq]))
    exact (mul_eq_one_comm_of_equiv e').mp iso
  refine ⟨par, ⟨{ c := c, iso := iso, coiso := coiso, mul := ?_, unit := ?_, parity := ?_ }⟩⟩
  · intro X Z
    rw [hc, hc, hc]
    exact mulS X Z
  · rw [hc]
    exact unitS
  · intro M
    rw [hc, hc]
    exact parS M

/-! ### The theorem -/

/-- **A graded-simple standard finite `*`-superalgebra of dimension `s²` is the matrix superalgebra
`End(ℂ^s)`** for some parities of `ℂ^s` (for Lemma 15.16): its left regular representation in a homogeneous
basis is graded-simple, of matrix type since the queer type has dimension `2 k²`, and of dimension
`(p + q)²` on the model. -/
theorem exists_matrixChart (hA : A.GradedSimple) (hstd : A.Standard) {s : ℕ} (hs : 0 < s)
    (hN : A.N = s ^ 2) : ∃ par : Fin s → ZMod 2, Nonempty (MatrixChart A s par) := by
  obtain ⟨V, par0, Viso, Vco, Vγ⟩ := exists_homogeneousBasis A.γ A.γ_invol A.γ_herm
  have h0 : EvenRep A (gradingOp par0) (conjRep V A.leftMat) := (evenRep_leftMat A).conj V Viso Vco Vγ
  have hrange : ∀ {n' : Type} [Fintype n'] (W : Matrix (Fin A.N) n' ℂ),
      Set.range (conjRep W (conjRep V A.leftMat)) =
        (fun x => Wᴴ * x * W) '' ((imageSub par0 h0).carrier : Set (Matrix (Fin A.N) (Fin A.N) ℂ)) := by
    intro n' _ W
    rw [imageSub_carrier, ← Set.range_comp]
    rfl
  have hNpos : 0 < A.N := by rw [hN]; positivity
  rcases graded_classification par0 (imageSub par0 h0) (imageSub_gradedSimple hA par0 h0) with
    ⟨p, q, m, parM, W, W1, W2, W3, W4⟩ | ⟨k, m, parM, W, W1, W2, W3, W4⟩
  · have h1 := h0.conj W W1 W2 (gradingOp_mul_of_hom W par0 _ W3)
    have hG : gradingOp (fun j : (Fin p ⊕ Fin q) × Fin m =>
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) j.1 + parM j.2) =
        gradingOp (Sum.elim (fun _ : Fin p => (0 : ZMod 2)) (fun _ : Fin q => 1)) ⊗ₖ gradingOp parM := by
      rw [gradingOp, gradingOp, gradingOp, diagonal_kronecker_diagonal]
      congr 1
      funext j
      exact sgn_add _ _
    rw [hG] at h1
    have hcard := card_eq_of_unitary W W1 W2
    have hm : 0 < m := by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hcard
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hcard; omega
      · exact h
    refine exists_matrixChart_of_model hstd hs hN _ hm parM h1 ?_
    apply SetLike.coe_injective
    rw [LinearMap.coe_range, LinearMap.coe_range, hrange, W4]
    ext x
    simp [matrixModel, krOne_apply, eq_comm]
  · exfalso
    have h1 := h0.conj W W1 W2 (gradingOp_mul_of_hom W par0 _ W3)
    have hcard := card_eq_of_unitary W W1 W2
    have hm : 0 < m := by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hcard
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hcard; omega
      · exact h
    have hR : LinearMap.range (conjRep W (conjRep V A.leftMat)) = LinearMap.range (queerMap k m) := by
      apply SetLike.coe_injective
      rw [LinearMap.coe_range, LinearMap.coe_range, hrange, W4]
      ext x
      simp [queerModel, queerMap, eq_comm]
    have hdim := LinearMap.finrank_range_of_inj h1.inj
    rw [hR, LinearMap.finrank_range_of_inj (queerMap_injective k hm), Module.finrank_prod,
      Module.finrank_matrix, Module.finrank_fin_fun, Module.finrank_self, Fintype.card_fin, mul_one,
      hN] at hdim
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have : s ^ 2 = 0 := by rw [← hdim]
      exact absurd this (by positivity)
    · exact Evaluation.Odd.Matching.sq_ne_two_mul_sq hk (by rw [← hdim]; ring)

end SymPlGH.Algebra.SuperStar
