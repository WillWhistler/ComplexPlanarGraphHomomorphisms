module

public import SymPlGH.Evaluation.Symmetric.SeparabilityFibre
public import SymPlGH.Algebra.SuperStar.FrobeniusReading
public import SymPlGH.Algebra.SuperStar.Homogeneous
public import SymPlGH.Algebra.SuperStar.MatrixChart

/-!
# The separability operator of a special dagger Frobenius superalgebra and its supercentre

See Lemma 15.21 and Section 15 (`H_Y` is graded-simple; the two types of graded-simple
algebras).

Let `M : Matrix (Fin n) (Fin n × Fin n) ℂ` and `u` be a special dagger Frobenius matrix algebra
(`SpecialDaggerFrobeniusMatrix M (colOf u) 1`) with an even parity `γ`; no trace property of the counit is assumed.
Its separability operator in coordinates (`sepVec`, the expression of `UnitarySuperFibre.map_sepMor_mulVec`) is
`z ↦ Σ ± c₁ z c₂` for the cup `c = M^† u`.

* On a supercentral vector `t` the super flip followed by the product is the product (`flip_mul_supercentral`), so
  `sepVec t = (M c) t = t` (`sepVec_supercentral`): the cup multiplies to the unit since `M M^† = 1`.
* The left regular representation `x ↦ L_x` is a faithful unital multiplicative representation carrying the star
  `x* = L_x^† u` to the adjoint and the parity to the conjugation by `γ` (`frobRep_left`, `FrobRep`); conjugated by a
  unitary carrying `γ` to a diagonal grading its image is a graded `*`-subalgebra (`imageFrob`).
* If the separability operator is a multiple of the rank-one map onto the unit, `sepVec z = (⟨u, z⟩ / d²) u`, the
  supercentre is `ℂ u`, so the image is graded-simple (`imageFrob_gradedSimple`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix OrderedCoordinateMatrix SymPlGH.CopyPartition SymPlGH.Evaluation.Symmetric
open SymPlGH.Algebra.Super (GradedStarSub GradedSimple gradingOp gradedCommutant Supercommutes)
open SymPlGH.Tensor.Symmetry (ofEquiv_mulVec_apply)
open scoped Kronecker

variable {n : ℕ} (M : Matrix (Fin n) (Fin n × Fin n) ℂ) (u : Fin n → ℂ) (γ : Matrix (Fin n) (Fin n) ℂ)

/-! ### The separability operator in coordinates -/

/-- The separability operator with the cup replaced by a vector `w` of the tensor square:
`z ↦ M (1 ⊗ M S) (w ⊗ z)`, `S` the super flip. -/
def sepAt (w : Fin n × Fin n → ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  M *ᵥ ((1 ⊗ₖ (M * superFlipFin γ γ)) *ᵥ (ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *ᵥ vecTensor w z))

/-- **The separability operator in coordinates**: `sepAt` at the cup `M^† u`. -/
def sepVec (z : Fin n → ℂ) : Fin n → ℂ := sepAt M γ (Mᴴ *ᵥ u) z

/-- The associator reassociates tensors of vectors. -/
theorem prodAssoc_vecTensor (x y z : Fin n → ℂ) :
    ofEquiv (Equiv.prodAssoc (Fin n) (Fin n) (Fin n)) *ᵥ vecTensor (vecTensor x y) z =
      vecTensor x (vecTensor y z) := by
  funext ⟨a, b, c⟩
  rw [ofEquiv_mulVec_apply]
  simp [vecTensor, mul_assoc]

/-- The separability operator at `x ⊗ y` and `z` is `M` applied to `x` tensor `M` applied to the
    super flip of `y ⊗ z`. -/
theorem sepAt_vecTensor (x y z : Fin n → ℂ) :
    sepAt M γ (vecTensor x y) z = M *ᵥ vecTensor x (M *ᵥ (superFlipFin γ γ *ᵥ vecTensor y z)) := by
  rw [sepAt, prodAssoc_vecTensor, kron_mulVec_vecTensor, one_mulVec, ← mulVec_mulVec]

/-- The separability operator is additive in the tensor vector. -/
theorem sepAt_add (w w' : Fin n × Fin n → ℂ) (z : Fin n → ℂ) :
    sepAt M γ (w + w') z = sepAt M γ w z + sepAt M γ w' z := by
  rw [sepAt, sepAt, sepAt, vecTensor_add_left, mulVec_add, mulVec_add, mulVec_add]

/-- The separability operator commutes with scalar multiplication of the tensor vector. -/
theorem sepAt_smul (c : ℂ) (w : Fin n × Fin n → ℂ) (z : Fin n → ℂ) :
    sepAt M γ (c • w) z = c • sepAt M γ w z := by
  rw [sepAt, sepAt, vecTensor_smul_left, mulVec_smul, mulVec_smul, mulVec_smul]

/-- The separability operator is additive. -/
theorem sepAt_sum {ι : Type} (s : Finset ι) (w : ι → Fin n × Fin n → ℂ) (z : Fin n → ℂ) :
    sepAt M γ (∑ i ∈ s, w i) z = ∑ i ∈ s, sepAt M γ (w i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := sepAt_smul M γ 0 0 z
    rwa [zero_smul, zero_smul] at h
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sepAt_add, ih]

/-- **The super flip on an even second factor is the exchange.** -/
theorem flip_of_even {z : Fin n → ℂ} (hz : γ *ᵥ z = z) (w : Fin n → ℂ) :
    superFlipFin γ γ *ᵥ vecTensor w z = vecTensor z w := by
  rw [superFlipFin_mulVec_vecTensor, hz, ← vecTensor_add_right, ← smul_add]
  congr 1
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

variable {M u γ} (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1)

/-- **On a supercentral vector the super flip followed by the product is the product.** -/
theorem flip_mul_supercentral (hγγ : γ * γ = 1) {t : Fin n → ℂ}
    (heven : ∀ y, γ *ᵥ y = y → M *ᵥ vecTensor y t = M *ᵥ vecTensor t y)
    (hodd : ∀ y, γ *ᵥ y = -y → M *ᵥ vecTensor y t = M *ᵥ vecTensor (γ *ᵥ t) y) (x : Fin n → ℂ) :
    M *ᵥ (superFlipFin γ γ *ᵥ vecTensor x t) = M *ᵥ vecTensor x t := by
  set x₀ : Fin n → ℂ := (1 / 2 : ℂ) • (x + γ *ᵥ x) with hx₀
  set x₁ : Fin n → ℂ := (1 / 2 : ℂ) • (x - γ *ᵥ x) with hx₁
  have hγx₀ : γ *ᵥ x₀ = x₀ := by
    rw [hx₀, mulVec_smul, mulVec_add, mulVec_mulVec, hγγ, one_mulVec, add_comm]
  have hγx₁ : γ *ᵥ x₁ = -x₁ := by
    rw [hx₁, mulVec_smul, mulVec_sub, mulVec_mulVec, hγγ, one_mulVec, ← smul_neg, neg_sub]
  have hsum : x₀ + x₁ = x := by
    rw [hx₀, hx₁, ← smul_add]
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [superFlipFin_mulVec_vecTensor, ← hx₀, ← hx₁, mulVec_add, ← heven x₀ hγx₀, ← hodd x₁ hγx₁, ← mulVec_add,
    ← vecTensor_add_left, hsum]

omit laws in
/-- The tensor of vectors is additive over finite sums in its left factor. -/
theorem vecTensor_sum_left' {ι : Type} {m k : Type} (s : Finset ι) (f : ι → m → ℂ) (w : k → ℂ) :
    vecTensor (∑ i ∈ s, f i) w = ∑ i ∈ s, vecTensor (f i) w := by
  funext ij
  simp [vecTensor, Finset.sum_apply, Finset.sum_mul]

include laws in
/-- **The separability operator fixes the supercentral vectors** (the cup multiplies to the unit). -/
theorem sepVec_supercentral (hγγ : γ * γ = 1) {t : Fin n → ℂ}
    (heven : ∀ y, γ *ᵥ y = y → M *ᵥ vecTensor y t = M *ᵥ vecTensor t y)
    (hodd : ∀ y, γ *ᵥ y = -y → M *ᵥ vecTensor y t = M *ᵥ vecTensor (γ *ᵥ t) y) :
    sepVec M u γ t = t := by
  have hpure : ∀ x y : Fin n → ℂ, sepAt M γ (vecTensor x y) t = M *ᵥ vecTensor (M *ᵥ vecTensor x y) t := by
    intro x y
    rw [sepAt_vecTensor, flip_mul_supercentral hγγ heven hodd, frob_assoc M u laws]
  have key : ∀ w : Fin n × Fin n → ℂ, sepAt M γ w t = M *ᵥ vecTensor (M *ᵥ w) t := by
    intro w
    conv_lhs => rw [vec_eq_sum w]
    conv_rhs => rw [vec_eq_sum w]
    rw [sepAt_sum, mulVec_sum, vecTensor_sum_left', mulVec_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [sepAt_smul, hpure, mulVec_smul, vecTensor_smul_left, mulVec_smul]
  rw [sepVec, key, mulVec_mulVec, laws.special, one_mulVec, frob_unit_left M u laws]

/-! ### The left regular representation -/

omit laws in
variable (M) in
/-- The left regular representation as a linear map. -/
def leftL : (Fin n → ℂ) →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := leftOf M
  map_add' x y := FinSuperStarAlgebra.mat_ext_mulVec fun w => by
    rw [add_mulVec, leftAction_mulVec, leftAction_mulVec, leftAction_mulVec, vecTensor_add_left, mulVec_add]
  map_smul' c x := FinSuperStarAlgebra.mat_ext_mulVec fun w => by
    rw [smul_mulVec, leftAction_mulVec, leftAction_mulVec, vecTensor_smul_left, mulVec_smul]
    rfl

omit laws in
/-- The linear left multiplication map applied to a vector is left multiplication by it. -/
theorem leftL_apply (x : Fin n → ℂ) : leftL M x = leftOf M x := rfl

variable (M u γ) in
/-- **A faithful representation of the Frobenius superalgebra**: injective, multiplicative, unital, carrying the star
`x* = L_x^† u` to the adjoint and the parity `γ` to the conjugation by `G`. -/
structure FrobRep {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ)
    (L : (Fin n → ℂ) →ₗ[ℂ] Matrix ι ι ℂ) : Prop where
  inj : Function.Injective L
  mul : ∀ x y, L (M *ᵥ vecTensor x y) = L x * L y
  one : L u = 1
  star : ∀ x, L (frobStar M u x) = (L x)ᴴ
  even : ∀ x, G * L x * G = L (γ *ᵥ x)

include laws in
/-- **The left regular representation is a faithful representation** with the parity `γ` itself. -/
theorem frobRep_left (hγγ : γ * γ = 1) (hγM : γ * M = M * (γ ⊗ₖ γ)) : FrobRep M u γ γ (leftL M) where
  inj x y hxy := by
    have h := congrArg (· *ᵥ u) hxy
    simp only [leftL_apply, leftAction_mulVec, frob_unit_right M u laws] at h
    exact h
  mul x y := frob_left_mul M u laws x y
  one := FinSuperStarAlgebra.mat_ext_mulVec fun w => by
    rw [leftL_apply, leftAction_mulVec, frob_unit_left M u laws, one_mulVec]
  star x := frob_left_star M u laws x
  even x := (frob_left_γ M γ x hγγ hγM).symm

omit laws in
/-- A representation conjugated by a unitary. -/
def conjL {ι ι' : Type} [Fintype ι] [Fintype ι'] (V : Matrix ι ι' ℂ) (L : (Fin n → ℂ) →ₗ[ℂ] Matrix ι ι ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] Matrix ι' ι' ℂ where
  toFun x := Vᴴ * L x * V
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl

omit laws in
/-- The conjugate of a linear map by a matrix applied to a vector is the matrix, the map and the
    adjoint matrix applied in turn. -/
theorem conjL_apply {ι ι' : Type} [Fintype ι] [Fintype ι'] (V : Matrix ι ι' ℂ) (L : (Fin n → ℂ) →ₗ[ℂ] Matrix ι ι ℂ)
    (x : Fin n → ℂ) : conjL V L x = Vᴴ * L x * V := rfl

omit laws in
/-- **Conjugating by a unitary that intertwines the gradings keeps a faithful representation.** -/
theorem FrobRep.conj {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {G : Matrix ι ι ℂ} {G' : Matrix ι' ι' ℂ} {L : (Fin n → ℂ) →ₗ[ℂ] Matrix ι ι ℂ}
    (h : FrobRep M u γ G L) (V : Matrix ι ι' ℂ) (Viso : Vᴴ * V = 1) (Vco : V * Vᴴ = 1)
    (hG : G * V = V * G') : FrobRep M u γ G' (conjL V L) where
  inj x y hxy := by
    apply h.inj
    have := congrArg (fun A => V * A * Vᴴ) hxy
    simp only [conjL_apply, ← Matrix.mul_assoc, Vco, Matrix.one_mul] at this
    simpa only [Matrix.mul_assoc, Vco, Matrix.mul_one] using this
  mul x y := by
    simp only [conjL_apply, h.mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, Vco, Matrix.one_mul]
  one := by rw [conjL_apply, h.one, Matrix.mul_one, Viso]
  star x := by
    rw [conjL_apply, conjL_apply, h.star, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  even x := by
    have hG' : Vᴴ * G = G' * Vᴴ := by
      have := congrArg (fun A => Vᴴ * A * Vᴴ) hG
      simp only [Matrix.mul_assoc] at this
      rwa [Vco, Matrix.mul_one, ← Matrix.mul_assoc Vᴴ V, Viso, Matrix.one_mul] at this
    rw [conjL_apply, conjL_apply, ← h.even]
    calc G' * (Vᴴ * L x * V) * G' = (G' * Vᴴ) * L x * (V * G') := by simp only [Matrix.mul_assoc]
      _ = Vᴴ * (G * L x * G) * V := by rw [← hG', ← hG]; simp only [Matrix.mul_assoc]

omit laws in
/-- **The image of a faithful representation** as a graded `*`-subalgebra. -/
def imageFrob {ι : Type} [Fintype ι] [DecidableEq ι] (par : ι → ZMod 2) {L : (Fin n → ℂ) →ₗ[ℂ] Matrix ι ι ℂ}
    (h : FrobRep M u γ (gradingOp par) L) : GradedStarSub par where
  carrier :=
    { carrier := Set.range L
      mul_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨M *ᵥ vecTensor x y, h.mul x y⟩
      one_mem' := ⟨u, h.one⟩
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add L x y⟩
      zero_mem' := ⟨0, map_zero L⟩
      algebraMap_mem' := fun c => ⟨c • u, by rw [map_smul, h.one, Algebra.algebraMap_eq_smul_one]⟩ }
  star_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨frobStar M u x, h.star x⟩
  graded_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨γ *ᵥ x, (h.even x).symm⟩

omit laws in
/-- The carrier of the image Frobenius algebra is the range of `L`. -/
theorem imageFrob_carrier {ι : Type} [Fintype ι] [DecidableEq ι] (par : ι → ZMod 2)
    {L : (Fin n → ℂ) →ₗ[ℂ] Matrix ι ι ℂ} (h : FrobRep M u γ (gradingOp par) L) :
    ((imageFrob par h).carrier : Set (Matrix ι ι ℂ)) = Set.range L := rfl

include laws in
/-- **The image is graded-simple when the separability operator is the rank-one map onto the unit**
(Lemmas 15.21 and 15.17): a supercentral vector is fixed by the separability operator, hence a multiple of the unit. -/
theorem imageFrob_gradedSimple (hγγ : γ * γ = 1) {d : ℂ}
    (hsep : ∀ z, sepVec M u γ z = ((star u ⬝ᵥ z) / d ^ 2) • u) {ι : Type} [Fintype ι] [DecidableEq ι]
    (par : ι → ZMod 2) {L : (Fin n → ℂ) →ₗ[ℂ] Matrix ι ι ℂ} (h : FrobRep M u γ (gradingOp par) L) :
    GradedSimple (imageFrob par h) := by
  have hneg : ∀ y, γ *ᵥ y = -y → gradingOp par * L y * gradingOp par = -L y := by
    intro y hy; rw [h.even, hy, map_neg]
  rintro _ ⟨t, rfl⟩ hz
  have heven : ∀ y, γ *ᵥ y = y → M *ᵥ vecTensor y t = M *ᵥ vecTensor t y := fun y hy => h.inj (by
    rw [h.mul, h.mul]
    exact (Super.Supercommutes.comm_of_even (hz (L y) ⟨y, rfl⟩) (by rw [h.even, hy])).symm)
  have hodd : ∀ y, γ *ᵥ y = -y → M *ᵥ vecTensor y t = M *ᵥ vecTensor (γ *ᵥ t) y := fun y hy => h.inj (by
    rw [h.mul, h.mul, ← h.even]
    exact Super.Supercommutes.odd_left (hz (L y) ⟨y, rfl⟩) (hneg y hy))
  have ht := sepVec_supercentral laws hγγ heven hodd
  rw [hsep] at ht
  refine ⟨(star u ⬝ᵥ t) / d ^ 2, ?_⟩
  calc L t = L (((star u ⬝ᵥ t) / d ^ 2) • u) := by rw [ht]
    _ = ((star u ⬝ᵥ t) / d ^ 2) • 1 := by rw [map_smul, h.one]

end SymPlGH.Algebra.SuperStar
