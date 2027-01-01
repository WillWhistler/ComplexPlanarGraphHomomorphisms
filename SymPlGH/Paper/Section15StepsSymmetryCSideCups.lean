module

public import SymPlGH.Paper.Section15StepsSymmetryCDualGrade

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.44(iii): the cups of the parts of grade zero of the strings of one side

For coordinates `e : A ≃ B` identifying a wire `A` with the reversed wire `B` of its dual, the cups are the vectors
`Σ_x x ⊗ e x` of `A ⊗ B` and `Σ_x e x ⊗ x` of `B ⊗ A` (`eqCup`, `eqCupD`); a map `M` of `A` is carried across them to
`M̄ = e Mᵀ e⁻¹` (`eqCupT`, `eqCup_transport`). For an orthogonal projection `P` of `A` the cups cut by `P ⊗ P̄` and
`P̄ ⊗ P` satisfy the two snake equations on the ranges (`eqCup_snake_zag`, `eqCup_snake_zig`).

For the string `X` of one side with dual flags `δ`, the dual string is the reversed string of the dual letters,
`e` its reversed coordinates (`sideRev`), and `P̄_X` is the part of grade zero of the dual string
(`sideT_gradeZeroProj`). So the parts of grade zero of the strings of one side and of their duals carry cups with
the snake equations (`sideCup_snake_zag`, `sideCup_snake_zig`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (e : A ≃ B)

/-- The cup `Σ_x x ⊗ e x` of `A ⊗ B`. -/
def eqCup : Matrix (A × B) Unit ℂ := Matrix.of fun p _ => if e p.1 = p.2 then 1 else 0

/-- The cup `Σ_x e x ⊗ x` of `B ⊗ A`. -/
def eqCupD : Matrix (B × A) Unit ℂ := Matrix.of fun p _ => if p.1 = e p.2 then 1 else 0

/-- The map `M̄ = e Mᵀ e⁻¹` of `B`, carried across the cups. -/
def eqCupT (M : Matrix A A ℂ) : Matrix B B ℂ := Matrix.of fun x y => M (e.symm y) (e.symm x)

variable {e}

theorem eqCupT_apply (M : Matrix A A ℂ) (x y : B) : eqCupT e M x y = M (e.symm y) (e.symm x) := rfl

theorem eqCupT_mul (M N : Matrix A A ℂ) : eqCupT e (M * N) = eqCupT e N * eqCupT e M := by
  ext x y
  simp only [eqCupT_apply, Matrix.mul_apply]
  rw [← e.symm.sum_comp]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem eqCupT_conjTranspose (M : Matrix A A ℂ) : eqCupT e Mᴴ = (eqCupT e M)ᴴ := by
  ext x y; simp [eqCupT_apply, Matrix.conjTranspose_apply]

theorem eqCupT_proj {P : Matrix A A ℂ} (hh : Pᴴ = P) (hi : P * P = P) :
    (eqCupT e P)ᴴ = eqCupT e P ∧ eqCupT e P * eqCupT e P = eqCupT e P :=
  ⟨by rw [← eqCupT_conjTranspose, hh], by rw [← eqCupT_mul, hi]⟩

/-- **A map is carried across the cup**: `(M ⊗ 1) s = (1 ⊗ M̄) s`. -/
theorem eqCup_transport (M : Matrix A A ℂ) :
    (M ⊗ₖ (1 : Matrix B B ℂ)) * eqCup e = ((1 : Matrix A A ℂ) ⊗ₖ eqCupT e M) * eqCup e := by
  ext ⟨x, y⟩ u
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, eqCup, Matrix.of_apply,
    Matrix.one_apply, eqCupT_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro z _ hz
    rw [if_neg]
    intro h
    exact hz (by rw [h]; simp)
  · simp

/-- The entries of the cup cut by `P ⊗ P̄`: `P x (e⁻¹ y)`. -/
theorem eqCup_cut_apply {P : Matrix A A ℂ} (hi : P * P = P) (x : A) (y : B) (u : Unit) :
    ((P ⊗ₖ eqCupT e P) * eqCup e) (x, y) u = P x (e.symm y) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, eqCup, Matrix.of_apply, eqCupT_apply,
    mul_ite, mul_one, mul_zero]
  have : ∀ x' : A, (∑ y' : B, if e x' = y' then P x x' * P (e.symm y') (e.symm y) else 0) =
      P x x' * P x' (e.symm y) := fun x' => by simp
  simp only [this]
  rw [← Matrix.mul_apply, hi]

/-- The entries of the adjoint cup cut by `P̄ ⊗ P`: `P (e⁻¹ y) x`. -/
theorem eqCupD_cut_apply {P : Matrix A A ℂ} (hi : P * P = P) (u : Unit) (y : B) (x : A) :
    ((eqCupD e)ᴴ * (eqCupT e P ⊗ₖ P)) u (y, x) = P (e.symm y) x := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, eqCupD, Matrix.of_apply, eqCupT_apply,
    Matrix.conjTranspose_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  have : ∀ x' : A, (∑ y' : B, if y' = e x' then P (e.symm y) (e.symm y') * P x' x else 0) =
      P (e.symm y) x' * P x' x := fun x' => by simp
  rw [Finset.sum_comm]
  simp only [this]
  rw [← Matrix.mul_apply, hi]

theorem proj_cube_apply {P : Matrix A A ℂ} (hi : P * P = P) (x y : A) :
    ∑ x', ∑ w, P x x' * P x' w * P w y = P x y := by
  have := congrFun (congrFun (show P * P * P = P by rw [hi, hi]) x) y
  rw [← this, Matrix.mul_apply]
  refine (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]

/-- **The first snake equation on the range of `P`**: `(P ⊗ ev)(coev ⊗ P) = P`, with `coev = (P ⊗ P̄) s` and
`ev = s̄^* (P̄ ⊗ P)`, through the associator and the unitors. -/
theorem eqCup_snake_zag {P : Matrix A A ℂ} (hi : P * P = P) :
    (P ⊗ₖ ((eqCupD e)ᴴ * (eqCupT e P ⊗ₖ P))) *
        ((((P ⊗ₖ eqCupT e P) * eqCup e) ⊗ₖ P).submatrix (Equiv.prodAssoc A B A).symm id) =
      Matrix.of fun (x : A × Unit) (y : Unit × A) => P x.1 y.2 := by
  ext ⟨x, u⟩ ⟨v, y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, id_eq, Matrix.of_apply, eqCup_cut_apply hi, eqCupD_cut_apply hi,
    Fintype.sum_unique]
  calc ∑ x', ∑ y', ∑ a, P x x' * P (e.symm y') a * (P x' (e.symm y') * P a y)
      = ∑ x', ∑ y', P x x' * P x' (e.symm y') * (∑ a, P (e.symm y') a * P a y) := by
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ x', ∑ w, P x x' * P x' w * P w y := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Equiv.symm_apply_apply, ← Matrix.mul_apply, hi]
    _ = P x y := proj_cube_apply hi x y

/-- **The second snake equation on the range of `P̄`**: `(ev ⊗ P̄)(P̄ ⊗ coev) = P̄`. -/
theorem eqCup_snake_zig {P : Matrix A A ℂ} (hi : P * P = P) :
    ((((eqCupD e)ᴴ * (eqCupT e P ⊗ₖ P)) ⊗ₖ eqCupT e P).submatrix id (Equiv.prodAssoc B A B).symm) *
        (eqCupT e P ⊗ₖ ((P ⊗ₖ eqCupT e P) * eqCup e)) =
      Matrix.of fun (x : Unit × B) (y : B × Unit) => eqCupT e P x.2 y.1 := by
  ext ⟨u, x⟩ ⟨y, v⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply,
    Equiv.prodAssoc_symm_apply, id_eq, Matrix.of_apply, eqCup_cut_apply hi, eqCupD_cut_apply hi, eqCupT_apply,
    Fintype.sum_unique]
  calc ∑ b, ∑ a, ∑ b', P (e.symm b) a * P (e.symm b') (e.symm x) * (P (e.symm y) (e.symm b) * P a (e.symm b'))
      = ∑ b, ∑ b', P (e.symm y) (e.symm b) * (∑ a, P (e.symm b) a * P a (e.symm b')) *
          P (e.symm b') (e.symm x) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ w, ∑ w', P (e.symm y) w * P w w' * P w' (e.symm x) := by
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← Matrix.mul_apply, hi]
    _ = P (e.symm y) (e.symm x) := proj_cube_apply hi _ _

end Generic

section Side

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)
  (b : Bool)

/-- The carried map across the cups of a string of one side is its reversed transpose. -/
theorem eqCupT_sideRev {δ : List Bool} (M : Matrix (stringWire d (sideString b δ)) (stringWire d (sideString b δ)) ℂ) :
    eqCupT (sideRev d b δ) M = sideT M := rfl

/-- **The part of grade zero of the dual string is carried across the cups**:
`P̄_X = P_{X̄}` for a string of one side. -/
theorem eqCupT_gradeZeroProj (δ : List Bool) :
    eqCupT (sideRev d b δ) (gradeZeroProj d (sideString b δ)) = gradeZeroProj d (sideString b (revFlags δ)) :=
  sideT_gradeZeroProj d b δ

/-- **The first snake equation for the part of grade zero of a string of one side** and of its dual. -/
theorem sideCup_snake_zag (δ : List Bool) :
    (gradeZeroProj d (sideString b δ) ⊗ₖ ((eqCupD (sideRev d b δ))ᴴ *
        (gradeZeroProj d (sideString b (revFlags δ)) ⊗ₖ gradeZeroProj d (sideString b δ)))) *
        ((((gradeZeroProj d (sideString b δ) ⊗ₖ gradeZeroProj d (sideString b (revFlags δ))) *
          eqCup (sideRev d b δ)) ⊗ₖ gradeZeroProj d (sideString b δ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id) =
      Matrix.of fun (x : stringWire d (sideString b δ) × Unit) (y : Unit × stringWire d (sideString b δ)) =>
        gradeZeroProj d (sideString b δ) x.1 y.2 := by
  rw [← eqCupT_gradeZeroProj]
  exact eqCup_snake_zag (gradeZeroProj_idem d _)

/-- **The second snake equation for the part of grade zero of a string of one side** and of its dual. -/
theorem sideCup_snake_zig (δ : List Bool) :
    ((((eqCupD (sideRev d b δ))ᴴ * (gradeZeroProj d (sideString b (revFlags δ)) ⊗ₖ
        gradeZeroProj d (sideString b δ))) ⊗ₖ gradeZeroProj d (sideString b (revFlags δ))).submatrix id
        (Equiv.prodAssoc _ _ _).symm) *
        (gradeZeroProj d (sideString b (revFlags δ)) ⊗ₖ ((gradeZeroProj d (sideString b δ) ⊗ₖ
          gradeZeroProj d (sideString b (revFlags δ))) * eqCup (sideRev d b δ))) =
      Matrix.of fun (x : Unit × stringWire d (sideString b (revFlags δ)))
        (y : stringWire d (sideString b (revFlags δ)) × Unit) =>
        gradeZeroProj d (sideString b (revFlags δ)) x.2 y.1 := by
  rw [← eqCupT_gradeZeroProj]
  exact eqCup_snake_zig (gradeZeroProj_idem d _)

end Side

end SymPlGH.Paper.Section15Steps
