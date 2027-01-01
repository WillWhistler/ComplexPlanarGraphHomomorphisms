module

public import SymPlGH.Evaluation.Symmetric.Fibre
public import SymPlGH.Tensor.Symmetry.SuperBraidedFibre
public import SymPlGH.Algebra.SuperStar.SeparabilityTensor
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra

/-!
# The separability morphism of an algebra object and its reading in a super fibre

See Section 15: under the chart the rank-one projection onto `eta / |eta|` is the separability tensor of `X`, `H_Y` is
graded-simple in every verifying component and is a matrix superalgebra `End(S_Y)` with `dim S_Y = d_B` (the super
fibre `ω`).

For an object `X` of a symmetric monoidal dagger category with a product `m : X ⊗ X ⟶ X` and a unit
`η : 𝟙 ⟶ X`, the separability morphism `sepMor d m η : X ⟶ X` is the cup `m^† η` on the left,
the symmetry of its second leg with the input, and two products:
`z ↦ ∑ ± e_i z e_i^*`. It is built from the product, the unit, the adjoint and the symmetry only.

* `UnitarySuperFibre.map_sepMor_mulVec`: its reading in a unitary super fibre, in the coordinates of
  the reading `M = ω(m) J` of the product, the reading `u` of the unit and the parity of `X`;
* `FinSuperStarAlgebra.sep_mulVec_eq`: the same expression computes the separability operator of a
  finite `*`-superalgebra;
* `UnitarySuperFibre.sep_eq_map_sepMor`: so the reading of `sepMor` is the separability operator of
  any finite `*`-superalgebra whose product, unit and parity are the readings of `m`, `η` and the
  parity of `X`;
* `UnitarySuperFibre.gradedSimple_iff_sepMor`: **that superalgebra is graded-simple exactly when
  `sepMor d m η = c • (η^† ≫ η)` for a scalar `c`**, an equation of morphisms of the category; by
  faithfulness of `ω` it does not depend on the super fibre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar SymPlGH.Tensor.Symmetry
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The cup `m^† η : 𝟙 ⟶ X ⊗ X` of an algebra object. -/
def algCup (d : MonoidalDagger C) {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) : 𝟙_ C ⟶ X ⊗ X :=
  η ≫ d.adjoint m

/-- **The separability morphism** of an algebra object (Lemma 15.21): the cup on the left, the
symmetry of its second leg with the input, then the two products. -/
def sepMor (d : MonoidalDagger C) {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) : X ⟶ X :=
  (λ_ X).inv ≫ (algCup d m η ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ ((β_ X X).hom ≫ m)) ≫ m

/-- The super flip on pure tensors: `x ⊗ y ↦ y ⊗ ev x + γ y ⊗ od x`. -/
theorem superFlipFin_mulVec_vecTensor {p q : ℕ} (γX : Matrix (Fin p) (Fin p) ℂ)
    (γY : Matrix (Fin q) (Fin q) ℂ) (x : Fin p → ℂ) (y : Fin q → ℂ) :
    superFlipFin γX γY *ᵥ vecTensor x y =
      vecTensor y ((1 / 2 : ℂ) • (x + γX *ᵥ x)) + vecTensor (γY *ᵥ y) ((1 / 2 : ℂ) • (x - γX *ᵥ x)) := by
  have hK : ((1 / 2 : ℂ) • (1 + γX ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) +
      (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ γY - γX ⊗ₖ γY)) *ᵥ vecTensor x y =
      (1 / 2 : ℂ) • (vecTensor x y + vecTensor (γX *ᵥ x) y + vecTensor x (γY *ᵥ y) -
        vecTensor (γX *ᵥ x) (γY *ᵥ y)) := by
    rw [smul_mulVec, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, kron_mulVec_vecTensor,
      kron_mulVec_vecTensor, kron_mulVec_vecTensor, one_mulVec, one_mulVec]
  rw [superFlipFin, ← mulVec_mulVec, hK]
  funext ⟨j, i⟩
  rw [ofEquiv_mulVec_apply]
  simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, vecTensor, smul_eq_mul]
  ring

namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d)

/-- The fibre of a right whiskering through the tensor isometry. -/
theorem map_whiskerRight_mulVec {Y Y' : C} (f : Y ⟶ Y') (Z : C) (v : Fin (ω.n Y) × Fin (ω.n Z) → ℂ) :
    ω.map (f ▷ Z) *ᵥ (ω.J Y Z *ᵥ v) = ω.J Y' Z *ᵥ ((ω.map f ⊗ₖ 1) *ᵥ v) := by
  rw [mulVec_mulVec, ← MonoidalCategory.tensorHom_id, ω.j_natural, ω.map_id, ← mulVec_mulVec]

/-- The fibre of a left whiskering through the tensor isometry. -/
theorem map_whiskerLeft_mulVec (Y : C) {Z Z' : C} (g : Z ⟶ Z') (v : Fin (ω.n Y) × Fin (ω.n Z) → ℂ) :
    ω.map (Y ◁ g) *ᵥ (ω.J Y Z *ᵥ v) = ω.J Y Z' *ᵥ ((1 ⊗ₖ ω.map g) *ᵥ v) := by
  rw [mulVec_mulVec, ← MonoidalCategory.id_tensorHom, ω.j_natural, ω.map_id, ← mulVec_mulVec]

/-- Through the tensor isometries, the fibre of the associator is the reassociation of coordinates. -/
theorem map_associator_mulVec (X Y Z : C) (w : (Fin (ω.n X) × Fin (ω.n Y)) × Fin (ω.n Z) → ℂ) :
    ω.map (α_ X Y Z).hom *ᵥ (ω.J (X ⊗ Y) Z *ᵥ ((ω.J X Y ⊗ₖ 1) *ᵥ w)) =
      ω.J X (Y ⊗ Z) *ᵥ ((1 ⊗ₖ ω.J Y Z) *ᵥ (ofEquiv (Equiv.prodAssoc _ _ _) *ᵥ w)) := by
  rw [mulVec_mulVec, mulVec_mulVec, ω.J_assoc, ← mulVec_mulVec, ← mulVec_mulVec]

/-- The fibre of the inverse left unitor sends `z` to the tensor isometry applied to `1 ⊗ z`. -/
theorem map_leftUnitor_inv_mulVec (X : C) (z : Fin (ω.n X) → ℂ) :
    ω.map (λ_ X).inv *ᵥ z = ω.J (𝟙_ C) X *ᵥ vecTensor (fun _ => 1) z := by
  set P := ofEquiv ((Equiv.prodCongr (finCongr ω.unit_dim) (Equiv.refl _)).trans
      (Equiv.uniqueProd (Fin (ω.n X)) (Fin 1))) with hP
  have hl : ω.map (λ_ X).hom * ω.J (𝟙_ C) X = P := ω.J_unitLeft X
  have hinv : ω.map (λ_ X).inv * ω.map (λ_ X).hom = 1 := by
    rw [← ω.map_comp, Iso.hom_inv_id, ω.map_id]
  have hPP : P * Pᴴ = 1 := by
    rw [hP, ofEquiv_adj, ofEquiv_mul]
    ext a b
    simp [ofEquiv_apply, Matrix.one_apply]
  have e1 : ω.map (λ_ X).inv = ω.J (𝟙_ C) X * Pᴴ := by
    calc ω.map (λ_ X).inv = ω.map (λ_ X).inv * (P * Pᴴ) := by rw [hPP, Matrix.mul_one]
      _ = ω.map (λ_ X).inv * ω.map (λ_ X).hom * ω.J (𝟙_ C) X * Pᴴ := by
        rw [← hl]; simp only [Matrix.mul_assoc]
      _ = ω.J (𝟙_ C) X * Pᴴ := by rw [hinv, Matrix.one_mul]
  rw [e1, ← mulVec_mulVec, hP, ofEquiv_adj]
  congr 1
  funext k
  rw [ofEquiv_mulVec_apply, Equiv.symm_symm]
  simp [vecTensor]

/-- **The reading of the separability morphism** in the coordinates of the reading
`M = ω(m) J` of the product, `u` of the unit and the parity of `X`. -/
theorem map_sepMor_mulVec {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (z : Fin (ω.n X) → ℂ) :
    ω.map (sepMor d m η) *ᵥ z =
      (ω.map m * ω.J X X) *ᵥ ((1 ⊗ₖ ((ω.map m * ω.J X X) * superFlipFin (ω.γ X) (ω.γ X))) *ᵥ
        (ofEquiv (Equiv.prodAssoc _ _ _) *ᵥ
          vecTensor ((ω.map m * ω.J X X)ᴴ *ᵥ fun k => ω.map η k ω.unitIdx) z)) := by
  set M := ω.map m * ω.J X X with hM
  set u : Fin (ω.n X) → ℂ := fun k => ω.map η k ω.unitIdx with hu
  have hJ := (ω.j_unitary X X).2
  have hmM : ω.map m = M * (ω.J X X)ᴴ := by rw [hM, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hη : ω.map η *ᵥ (fun _ => (1 : ℂ)) = u := by
    funext k
    simp only [mulVec, dotProduct, mul_one, hu]
    rw [Finset.sum_eq_single ω.unitIdx (fun j _ hj => absurd (ω.eq_unitIdx j) hj) (by simp)]
  have hcup : ω.map (algCup d m η) *ᵥ (fun _ => (1 : ℂ)) = ω.J X X *ᵥ (Mᴴ *ᵥ u) := by
    rw [algCup, ω.map_comp, ← mulVec_mulVec, hη, ω.map_adjoint, hmM, conjTranspose_mul,
      conjTranspose_conjTranspose, ← mulVec_mulVec]
  have hβm : ω.map ((β_ X X).hom ≫ m) * ω.J X X = M * superFlipFin (ω.γ X) (ω.γ X) := by
    rw [ω.map_comp, Matrix.mul_assoc, ω.braiding, ← Matrix.mul_assoc]
  simp only [sepMor, ω.map_comp]
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    map_leftUnitor_inv_mulVec, map_whiskerRight_mulVec, kron_mulVec_vecTensor, one_mulVec, hcup]
  have hw : vecTensor (ω.J X X *ᵥ (Mᴴ *ᵥ u)) z =
      (ω.J X X ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) *ᵥ vecTensor (Mᴴ *ᵥ u) z := by
    rw [kron_mulVec_vecTensor, one_mulVec]
  rw [hw, map_associator_mulVec, map_whiskerLeft_mulVec]
  simp only [mulVec_mulVec]
  congr 1
  rw [← Matrix.mul_assoc (1 ⊗ₖ ω.map ((β_ X X).hom ≫ m)) (1 ⊗ₖ ω.J X X),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hβm]
  simp only [hM, Matrix.mul_assoc]

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric

namespace SymPlGH.Algebra.SuperStar

open Matrix OrderedCoordinateMatrix SymPlGH.Evaluation.Symmetric SymPlGH.Tensor.Symmetry
open scoped Kronecker

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

/-- The trace of the super star of a vector is the conjugate of its trace. -/
theorem τ_sstar (x : Fin A.N → ℂ) : A.τ (A.sstar x) = star (A.τ x) := by
  rw [← mul_one' (A.sstar x), τ_form, ← inner_conj]; rfl

/-- The super star of the basis vector at `a` has entry `star (A.τ (A.mul e_a e_b))` at `b`. -/
theorem sstar_single_apply (a b : Fin A.N) :
    A.sstar (Pi.single a 1) b = star (A.τ (A.mul (Pi.single a 1) (Pi.single b 1))) := by
  have h : A.sstar (Pi.single a 1) b = inner (Pi.single b 1) (A.sstar (Pi.single a 1)) := by
    simp [inner, dotProduct, Pi.single_apply]
  rw [h, inner_eq_τ, ← sstar_mul, τ_sstar]

/-- **The separability operator in the coordinates of the product, the unit and the parity**: the
expression of `UnitarySuperFibre.map_sepMor_mulVec`. -/
theorem sep_mulVec_eq (z : Fin A.N → ℂ) :
    A.sep *ᵥ z = A.m *ᵥ ((1 ⊗ₖ (A.m * superFlipFin A.γ A.γ)) *ᵥ
      (ofEquiv (Equiv.prodAssoc _ _ _) *ᵥ vecTensor (A.mᴴ *ᵥ A.u) z)) := by
  have hc : ∀ a b, (A.mᴴ *ᵥ A.u) (a, b) = A.sstar (Pi.single a 1) b := by
    intro a b
    have hcol : A.mul (Pi.single a 1) (Pi.single b 1) = fun k => A.m k (a, b) := by
      funext k
      simp only [mul, mulVec, dotProduct, vecTensor]
      rw [Finset.sum_eq_single (a, b)]
      · simp
      · rintro ⟨a', b'⟩ _ hne
        by_cases ha : a' = a
        · subst ha
          have hb : b' ≠ b := fun hb => hne (by rw [hb])
          simp [hb]
        · simp [Pi.single_apply, ha]
      · simp
    rw [sstar_single_apply, hcol]
    simp only [mulVec, dotProduct, conjTranspose_apply, τ, star_sum, star_mul', _root_.star_star,
      Pi.star_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have ht : ofEquiv (Equiv.prodAssoc (Fin A.N) (Fin A.N) (Fin A.N)) *ᵥ vecTensor (A.mᴴ *ᵥ A.u) z =
      ∑ a, vecTensor (Pi.single a 1) (vecTensor (A.sstar (Pi.single a 1)) z) := by
    funext ⟨a, b, c⟩
    rw [ofEquiv_mulVec_apply, Finset.sum_apply, Finset.sum_eq_single a]
    · simp [vecTensor, hc]
    · intro a' _ ha'; simp [vecTensor, Ne.symm ha']
    · simp
  have hF : ∀ w, (A.m * superFlipFin A.γ A.γ) *ᵥ vecTensor w z =
      A.mul z (A.ev w) + A.mul (A.γ *ᵥ z) (A.od w) := by
    intro w
    rw [← mulVec_mulVec, superFlipFin_mulVec_vecTensor, mulVec_add]; rfl
  rw [ht, mulVec_sum, mulVec_sum, sep, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kron_mulVec_vecTensor, one_mulVec, hF, regular_Φ_mulVec, ← mul_add]; rfl

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar

namespace SymPlGH.Evaluation.Symmetric

universe u v

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar SymPlGH.Tensor.Symmetry
open scoped Kronecker

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]


namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d)

/-- **The reading of the separability morphism is the separability operator** of a finite
`*`-superalgebra whose product, unit and parity are the readings of `m`, `η` and the parity of `X`
(Lemma 15.21 in the fibre). -/
theorem sep_eq_map_sepMor {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (B : FinSuperStarAlgebra)
    (hN : B.N = ω.n X)
    (hm : ∀ k i j, B.m k (i, j) = (ω.map m * ω.J X X) (Fin.cast hN k) (Fin.cast hN i, Fin.cast hN j))
    (hu : ∀ k, B.u k = ω.map η (Fin.cast hN k) ω.unitIdx)
    (hγ : ∀ k l, B.γ k l = ω.γ X (Fin.cast hN k) (Fin.cast hN l)) :
    ∀ k l, B.sep k l = ω.map (sepMor d m η) (Fin.cast hN k) (Fin.cast hN l) := by
  obtain ⟨N, γ, mB, uB, st, γ_invol, γ_herm, assoc, unit_left, unit_right, even, star_mul,
    star_star, star_even, trace, form⟩ := B
  dsimp only at hN hm hu hγ ⊢
  subst hN
  simp only [Fin.cast_eq_self] at hm hu hγ ⊢
  have em : mB = ω.map m * ω.J X X := by ext k ⟨i, j⟩; exact hm k i j
  have eu : uB = fun k => ω.map η k ω.unitIdx := funext hu
  have eγ : γ = ω.γ X := by ext k l; exact hγ k l
  subst em eu eγ
  have key := fun z => (FinSuperStarAlgebra.sep_mulVec_eq (A := ⟨ω.n X, ω.γ X, ω.map m * ω.J X X,
    fun k => ω.map η k ω.unitIdx, st, γ_invol, γ_herm, assoc, unit_left, unit_right, even, star_mul,
    star_star, star_even, trace, form⟩) z).trans (ω.map_sepMor_mulVec m η z).symm
  have hmat := FinSuperStarAlgebra.mat_ext_mulVec key
  intro k l
  rw [hmat]

/-- The reading of `η^† ≫ η` is `u uᴴ`. -/
theorem map_unit_adjoint {X : C} (η : 𝟙_ C ⟶ X) :
    ω.map (d.adjoint η ≫ η) = vecMulVec (fun k => ω.map η k ω.unitIdx)
      (star fun k => ω.map η k ω.unitIdx) := by
  rw [ω.map_comp, ω.map_adjoint]
  ext k l
  rw [Matrix.mul_apply, Finset.sum_eq_single ω.unitIdx (fun j _ hj => absurd (ω.eq_unitIdx j) hj) (by simp)]
  simp [vecMulVec_apply]

/-- **Graded simplicity of the read algebra is an equation of morphisms** (Lemmas 15.21 and 15.17):
a finite `*`-superalgebra whose product, unit and parity are the readings of `m`, `η` and the parity
of `X` is graded-simple exactly when `sepMor d m η = c • (η^† ≫ η)` for a scalar `c`. The equation
does not mention `ω`, so it is carried by every functor preserving the product, the unit, the
adjoint and the symmetry, and it holds for one faithful super fibre exactly when it holds for all. -/
theorem gradedSimple_iff_sepMor {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (B : FinSuperStarAlgebra)
    (hN : B.N = ω.n X)
    (hm : ∀ k i j, B.m k (i, j) = (ω.map m * ω.J X X) (Fin.cast hN k) (Fin.cast hN i, Fin.cast hN j))
    (hu : ∀ k, B.u k = ω.map η (Fin.cast hN k) ω.unitIdx)
    (hγ : ∀ k l, B.γ k l = ω.γ X (Fin.cast hN k) (Fin.cast hN l)) :
    B.GradedSimple ↔ ∃ c : ℂ, sepMor d m η = c • (d.adjoint η ≫ η) := by
  have hsep := ω.sep_eq_map_sepMor m η B hN hm hu hγ
  have hU := ω.map_unit_adjoint η
  rw [FinSuperStarAlgebra.gradedSimple_iff_sep]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ω.injective ?_⟩
    rw [map_smul, hU]
    ext k l
    have := congrFun (congrFun hc (Fin.cast hN.symm k)) (Fin.cast hN.symm l)
    rw [hsep] at this
    simp only [Fin.cast_cast, Fin.cast_eq_self] at this
    rw [this]
    simp [vecMulVec_apply, hu]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext k l
    rw [hsep, hc, map_smul, hU]
    simp [vecMulVec_apply, hu]

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric
