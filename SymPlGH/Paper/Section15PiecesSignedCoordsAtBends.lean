module

public import SymPlGH.Tensor.Symmetry.SuperBraidedFibre
public import SymPlGH.Algebra.SuperStar.MatrixSuperalgebra

/-!
# Closures by a conjugate pair are traces in a unitary super fibre

Theorem 13.32(a)(ii): cups that satisfy the two snake equations and give every map of their wire to itself the same
closed value on the left and on the right are carried to standard cups up to a unitary, so that the closed value of a
map by them is the trace of its matrix.

* `UnitarySuperFibre.closure_pair_eq_trace`: for a pair `R : 𝟙 → X̄ ⊗ X`, `R̄ : 𝟙 → X ⊗ X̄` with the two snake
  equations and equal closures on the two sides, `R̄ (f ⊗ 1) R̄^† = Tr ω(f)`.
* `UnitarySuperFibre.map_whiskerRight_pair`: the reading of `f ▷ Y`.

Paper: Theorem 13.32(a)(ii).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d)

/-- The fibre of `f ▷ Y` is `ω.map f ⊗ₖ 1` conjugated by the tensor isometry `ω.J X Y`. -/
theorem map_whiskerRight_pair {X Y : C} (f : X ⟶ X) :
    ω.map (f ▷ Y) = ω.J X Y * (ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n Y)) (Fin (ω.n Y)) ℂ)) * (ω.J X Y)ᴴ := by
  have h := ω.j_natural f (𝟙 Y)
  rw [tensorHom_id, ω.map_id] at h
  rw [← h, Matrix.mul_assoc, (ω.j_unitary X Y).2, Matrix.mul_one]

/-- **The closure by a conjugate pair is the trace in the fibre** (Theorem 13.32(a)(ii)): for cups `R : 𝟙 → X̄ ⊗ X`
and `R̄ : 𝟙 → X ⊗ X̄` with the two snake equations and equal closures on the two sides, the closure
`R̄ (f ⊗ 1) R̄^†` of an endomorphism `f` is `Tr ω(f)`. -/
theorem closure_pair_eq_trace {X Xb : C} (R : 𝟙_ C ⟶ Xb ⊗ X) (Rb : 𝟙_ C ⟶ X ⊗ Xb)
    (h1 : (λ_ X).inv ≫ (Rb ▷ X) ≫ (α_ X Xb X).hom ≫ (X ◁ d.adjoint R) ≫ (ρ_ X).hom = 𝟙 X)
    (h2 : (λ_ Xb).inv ≫ (R ▷ Xb) ≫ (α_ Xb X Xb).hom ≫ (Xb ◁ d.adjoint Rb) ≫ (ρ_ Xb).hom = 𝟙 Xb)
    (h3 : ∀ f : X ⟶ X, R ≫ (Xb ◁ f) ≫ d.adjoint R = Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb) (f : X ⟶ X) :
    Rb ≫ (f ▷ Xb) ≫ d.adjoint Rb = (ω.map f).trace • 𝟙 (𝟙_ C) := by
  obtain ⟨w, wiso, -, h1', -⟩ := ω.positiveBends X Xb R Rb h1 h2 h3
  have hJ := (ω.j_unitary X Xb).1
  let y : Fin (ω.n (X ⊗ Xb)) → ℂ := fun r => ω.map Rb r ω.unitIdx
  have hE : ∀ (v : Matrix (Fin (ω.n X) × Fin (ω.n Xb)) (Fin 1) ℂ) r,
      (ω.J X Xb * v * ofEquiv (finCongr ω.unit_dim)) r ω.unitIdx = (ω.J X Xb *ᵥ fun ij => v ij 0) r := by
    intro v r
    have h0 : (0 : Fin 1) = (finCongr ω.unit_dim) ω.unitIdx := Subsingleton.elim _ _
    rw [Matrix.mul_apply, Fin.sum_univ_one, ofEquiv_apply]
    simp only [h0, ↓reduceIte, mul_one]
    rfl
  let v0 : Fin (ω.n X) × Fin (ω.n Xb) → ℂ := fun ij => w ij.2 ij.1
  have hy0 : y = ω.J X Xb *ᵥ v0 := funext fun r => by
    change ω.map Rb r ω.unitIdx = _
    rw [h1']
    exact hE _ r
  have hentry : ∀ M : Matrix (Fin (ω.n (X ⊗ Xb))) (Fin (ω.n (X ⊗ Xb))) ℂ,
      ((ω.map Rb)ᴴ * M * ω.map Rb) ω.unitIdx ω.unitIdx = star y ⬝ᵥ (M *ᵥ y) := by
    intro M
    simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, y, Pi.star_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hv : (ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n Xb)) (Fin (ω.n Xb)) ℂ)) *ᵥ v0 =
      fun ab => ∑ c, ω.map f ab.1 c * w ab.2 c := by
    funext ab
    obtain ⟨a, b⟩ := ab
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, v0, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h3' : ∀ j k, ∑ i, star (w i j) * w i k = if j = k then 1 else 0 := fun j k => by
    have := congrFun (congrFun wiso j) k
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  apply ω.injective
  ext i j
  have hi := ω.eq_unitIdx i
  have hj := ω.eq_unitIdx j
  subst hi hj
  rw [ω.map_comp, ω.map_comp, ω.map_adjoint, map_smul, ω.map_id, ω.map_whiskerRight_pair, hentry]
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  have hMy : (ω.J X Xb * (ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n Xb)) (Fin (ω.n Xb)) ℂ)) * (ω.J X Xb)ᴴ) *ᵥ y =
      ω.J X Xb *ᵥ ((ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n Xb)) (Fin (ω.n Xb)) ℂ)) *ᵥ v0) := by
    rw [hy0, mulVec_mulVec, Matrix.mul_assoc (ω.J X Xb * _) (ω.J X Xb)ᴴ (ω.J X Xb), hJ, Matrix.mul_one,
      ← mulVec_mulVec]
  rw [hMy, hy0]
  change FinSuperStarAlgebra.inner (ω.J X Xb *ᵥ v0)
    (ω.J X Xb *ᵥ ((ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n Xb)) (Fin (ω.n Xb)) ℂ)) *ᵥ v0)) = _
  rw [inner_unitary _ hJ, hv]
  simp only [FinSuperStarAlgebra.inner, dotProduct, Fintype.sum_prod_type, Pi.star_apply, v0]
  calc ∑ a, ∑ b, star (w b a) * ∑ c, ω.map f a c * w b c
      = ∑ a, ∑ c, ω.map f a c * ∑ b, star (w b a) * w b c := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = (ω.map f).trace := by
        simp only [h3', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rfl

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric
