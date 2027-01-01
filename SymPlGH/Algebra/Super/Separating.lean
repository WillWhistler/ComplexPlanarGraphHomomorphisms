module

public import SymPlGH.Algebra.Super.Classification
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra

/-!
# A graded-simple subalgebra of the dimension of its space has a separating vector

See Section 21.

`exists_separating_of_finrank`: a graded-simple graded `*`-subalgebra `A ⊂ End(ℂ^n)` with
`dim A = n` has a vector `y₀` with `a y₀ = 0 → a = 0` for `a ∈ A`. By the classification of graded-simple subalgebras,
`A` is unitarily `End(ℂ^{p|q}) ⊗ 1_m` or `(M_k ⊗ Cl_1) ⊗ 1_m`; the dimension count `(p+q)² = (p+q) m`, resp.
`2k² = 2km`, gives `m = p + q`, resp. `m = k`, and `Σ_s e_s ⊗ e_s`, resp. `Σ_i e_i ⊗ e_0 ⊗ e_i`, is
separating.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.Super

open Matrix
open scoped BigOperators Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The dimension of a subalgebra carried by a unitary onto the range of an injective linear map. -/
theorem finrank_eq_of_conj {μ : Type} [Fintype μ] [DecidableEq μ] (A : Subalgebra ℂ (Matrix n n ℂ))
    (W : Matrix n μ ℂ) (hW1 : Wᴴ * W = 1) (hW2 : W * Wᴴ = 1) {M : Type} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (Φ : M →ₗ[ℂ] Matrix μ μ ℂ) (hΦ : Function.Injective Φ)
    (himg : (fun x => Wᴴ * x * W) '' (A : Set (Matrix n n ℂ)) = Set.range Φ) :
    Module.finrank ℂ A = Module.finrank ℂ M := by
  let conj : Matrix n n ℂ ≃ₗ[ℂ] Matrix μ μ ℂ :=
    { toFun := fun x => Wᴴ * x * W
      invFun := fun y => W * y * Wᴴ
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c x => by simp
      left_inv := fun x => by
        simp only [← Matrix.mul_assoc, hW2, Matrix.one_mul]
        rw [Matrix.mul_assoc, hW2, Matrix.mul_one]
      right_inv := fun y => by
        simp only [← Matrix.mul_assoc, hW1, Matrix.one_mul]
        rw [Matrix.mul_assoc, hW1, Matrix.mul_one] }
  have hmap : Submodule.map (conj : Matrix n n ℂ →ₗ[ℂ] Matrix μ μ ℂ) (Subalgebra.toSubmodule A) =
      LinearMap.range Φ := by
    apply SetLike.coe_injective
    rw [Submodule.map_coe, LinearMap.coe_range]
    exact himg
  rw [← Subalgebra.finrank_toSubmodule, ← LinearEquiv.finrank_map_eq conj, hmap,
    LinearMap.finrank_range_of_inj hΦ]

/-- If `W * Wᴴ = 1` and the conjugate `Wᴴ * a * W` vanishes, then `a = 0`. -/
theorem eq_zero_of_conj_eq_zero {μ : Type} [Fintype μ] [DecidableEq μ] (W : Matrix n μ ℂ) (hW2 : W * Wᴴ = 1)
    (a : Matrix n n ℂ) (h : Wᴴ * a * W = 0) : a = 0 := by
  have : W * (Wᴴ * a * W) * Wᴴ = a := by
    simp only [← Matrix.mul_assoc, hW2, Matrix.one_mul]
    rw [Matrix.mul_assoc, hW2, Matrix.mul_one]
  rw [← this, h, Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq n] in
/-- If `a` kills `W *ᵥ ξ`, then the conjugate `Wᴴ * a * W` kills `ξ`. -/
theorem conj_mulVec_eq_zero {μ : Type} [Fintype μ] [DecidableEq μ] (W : Matrix n μ ℂ)
    (a : Matrix n n ℂ) (ξ : μ → ℂ) (h : a *ᵥ (W *ᵥ ξ) = 0) : (Wᴴ * a * W) *ᵥ ξ = 0 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- The matrix model as the range of an injective linear map. -/
def matrixModelLin (p q m : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ →ₗ[ℂ]
    Matrix ((Fin p ⊕ Fin q) × Fin m) ((Fin p ⊕ Fin q) × Fin m) ℂ where
  toFun y := y ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  map_add' x y := by simp [Matrix.add_kronecker]
  map_smul' c x := by simp [Matrix.smul_kronecker]

/-- The queer model as the range of an injective linear map. -/
def queerModelLin (k m : ℕ) : (Matrix (Fin k) (Fin k) ℂ × Matrix (Fin k) (Fin k) ℂ) →ₗ[ℂ]
    Matrix ((Fin k × Fin 2) × Fin m) ((Fin k × Fin 2) × Fin m) ℂ where
  toFun yz := (yz.1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + yz.2 ⊗ₖ !![0, 1; 1, 0]) ⊗ₖ
    (1 : Matrix (Fin m) (Fin m) ℂ)
  map_add' x y := by simp [Matrix.add_kronecker]; abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_kronecker, ← smul_add, RingHom.id_apply]

/-- **A graded-simple subalgebra of the dimension of its space has a separating vector.** -/
theorem exists_separating_of_finrank (par : n → ZMod 2) (A : GradedStarSub par) (hA : GradedSimple A)
    (hdim : Module.finrank ℂ A.carrier = Fintype.card n) :
    ∃ y₀ : n → ℂ, ∀ a ∈ A.carrier, a *ᵥ y₀ = 0 → a = 0 := by
  by_cases hn : IsEmpty n
  · exact ⟨0, fun a _ _ => by ext i; exact isEmptyElim i⟩
  rw [not_isEmpty_iff] at hn
  rcases graded_classification par A hA with ⟨p, q, m, _, W, hW1, hW2, _, himg⟩ | ⟨k, m, _, W, hW1, hW2, _, himg⟩
  · -- matrix type
    have hcard := SymPlGH.Algebra.SuperStar.card_eq_of_unitary W hW1 hW2
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hcard
    have hpos : 0 < Fintype.card n := Fintype.card_pos
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.mul_zero] at hcard; omega
      · exact h
    have hpq0 : 0 < p + q := by
      rcases Nat.eq_zero_or_pos (p + q) with h | h
      · rw [h, Nat.zero_mul] at hcard; omega
      · exact h
    have hinj : Function.Injective (matrixModelLin p q m) := by
      intro x y hxy
      ext s t
      have := congrFun (congrFun hxy (s, ⟨0, hm0⟩)) (t, ⟨0, hm0⟩)
      simpa [matrixModelLin, Matrix.kroneckerMap_apply] using this
    have hrange : matrixModel p q m = Set.range (matrixModelLin p q m) := by
      ext x
      exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩
    have hfin := finrank_eq_of_conj A.carrier W hW1 hW2 (matrixModelLin p q m) hinj (himg.trans hrange)
    rw [hdim, Module.finrank_matrix, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard,
      Module.finrank_self, Nat.mul_one] at hfin
    have hm : m = p + q := Nat.eq_of_mul_eq_mul_left hpq0 hfin
    let e : Fin p ⊕ Fin q ≃ Fin m := finSumFinEquiv.trans (finCongr hm.symm)
    let ξ : (Fin p ⊕ Fin q) × Fin m → ℂ := fun sk => if e sk.1 = sk.2 then 1 else 0
    refine ⟨W *ᵥ ξ, fun a ha h0 => ?_⟩
    have hmem : Wᴴ * a * W ∈ matrixModel p q m := himg ▸ Set.mem_image_of_mem _ ha
    obtain ⟨y, hy⟩ := hmem
    have hz := conj_mulVec_eq_zero W a ξ h0
    rw [hy] at hz
    have hy0 : y = 0 := by
      ext s t
      have := congrFun hz (s, e t)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ξ, Pi.zero_apply] at this
      simpa [e.injective.eq_iff, eq_comm] using this
    apply eq_zero_of_conj_eq_zero W hW2
    rw [hy, hy0, Matrix.zero_kronecker]
  · -- queer type
    have hcard := SymPlGH.Algebra.SuperStar.card_eq_of_unitary W hW1 hW2
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    have hpos : 0 < Fintype.card n := Fintype.card_pos
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.mul_zero] at hcard; omega
      · exact h
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp only [h, Nat.zero_mul] at hcard; omega
      · exact h
    have hinj : Function.Injective (queerModelLin k m) := by
      intro x y hxy
      have h1 : ∀ i j, x.1 i j = y.1 i j := fun i j => by
        have := congrFun (congrFun hxy ((i, 0), ⟨0, hm0⟩)) ((j, 0), ⟨0, hm0⟩)
        simpa [queerModelLin, Matrix.kroneckerMap_apply] using this
      have h2 : ∀ i j, x.2 i j = y.2 i j := fun i j => by
        have := congrFun (congrFun hxy ((i, 0), ⟨0, hm0⟩)) ((j, 1), ⟨0, hm0⟩)
        simpa [queerModelLin, Matrix.kroneckerMap_apply] using this
      exact Prod.ext (Matrix.ext h1) (Matrix.ext h2)
    have hrange : queerModel k m = Set.range (queerModelLin k m) := by
      ext x
      exact ⟨fun ⟨y, z, h⟩ => ⟨(y, z), h.symm⟩, fun ⟨yz, h⟩ => ⟨yz.1, yz.2, h.symm⟩⟩
    have hfin := finrank_eq_of_conj A.carrier W hW1 hW2 (queerModelLin k m) hinj (himg.trans hrange)
    rw [hdim, Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
      Nat.mul_one, hcard] at hfin
    have hm : m = k := by
      have h' : k * (2 * m) = k * (2 * k) := by linarith [hfin]
      have := Nat.eq_of_mul_eq_mul_left hk0 h'
      omega
    let e : Fin k ≃ Fin m := finCongr hm.symm
    let ξ : (Fin k × Fin 2) × Fin m → ℂ := fun ibj => if ibj.1.2 = 0 ∧ e ibj.1.1 = ibj.2 then 1 else 0
    refine ⟨W *ᵥ ξ, fun a ha h0 => ?_⟩
    have hmem : Wᴴ * a * W ∈ queerModel k m := himg ▸ Set.mem_image_of_mem _ ha
    obtain ⟨y, z, hyz⟩ := hmem
    have hz := conj_mulVec_eq_zero W a ξ h0
    rw [hyz] at hz
    have hy0 : y = 0 := by
      ext i t
      have := congrFun hz ((i, 0), e t)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.add_apply, Matrix.one_apply, ξ, Pi.zero_apply] at this
      simpa [e.injective.eq_iff, eq_comm] using this
    have hz0 : z = 0 := by
      ext i t
      have := congrFun hz ((i, 1), e t)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply,
        Matrix.add_apply, Matrix.one_apply, ξ, Pi.zero_apply] at this
      simpa [e.injective.eq_iff, eq_comm] using this
    apply eq_zero_of_conj_eq_zero W hW2
    rw [hyz, hy0, hz0, Matrix.zero_kronecker, Matrix.zero_kronecker, zero_add, Matrix.zero_kronecker]

end SymPlGH.Algebra.Super
