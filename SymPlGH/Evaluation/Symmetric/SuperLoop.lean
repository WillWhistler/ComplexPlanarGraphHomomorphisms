module

public import SymPlGH.Evaluation.Symmetric.FrobeniusTrace

/-!
# The super loop of a Frobenius algebra object is the trace of its parity

See Section 15 (the super fibre `ω`: the symmetry is the super flip, and positive partial traces in `ω` are ordinary
partial traces without a parity weight; the positive relative bends are standard, and `H_Y = End(S_Y)`).

For an algebra object `(X, m, η)` whose Frobenius cup `R = η ≫ m^†` has equal positive closures, the closed
diagram `R ≫ β_{X,X} ≫ R^†`, the cup closed through the symmetry, reads in a unitary super fibre as the
trace of the parity of `ω(X)`, its superdimension (`UnitarySuperFibre.trace_γ_of_superLoop`). By the
positive bends of the fibre the cup is the ordinary cup `Σ_i e_i ⊗ w e_i` of a symmetric unitary `w`; it is
even, so the super flip acts on it as the parity of the first factor followed by the exchange, and the
pairing of the two is `Σ_{jk} γ_{jk} (w^† w)_{jk} = tr γ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar SymPlGH.Tensor.Symmetry
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d) {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X)

/-- **The super loop is the superdimension** (Section 15): for an algebra object with the unit
laws, the Frobenius law and equal positive closures of its cup `R`, if `R ≫ β_{X,X} ≫ R^† = c • 𝟙` then the
trace of the parity of `ω(X)` is `c`. -/
theorem trace_γ_of_superLoop
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m)
    (hclos : ∀ f : X ⟶ X, frobeniusCup d m η ≫ (X ◁ f) ≫ d.adjoint (frobeniusCup d m η) =
      frobeniusCup d m η ≫ (f ▷ X) ≫ d.adjoint (frobeniusCup d m η)) {c : ℂ}
    (hloop : frobeniusCup d m η ≫ (β_ X X).hom ≫ d.adjoint (frobeniusCup d m η) = c • 𝟙 (𝟙_ C)) :
    (ω.γ X).trace = c := by
  have zig := frobeniusCup_zigzag d m η hunitL hunitR hfrob
  obtain ⟨w, wiso, -, h1, h2⟩ := ω.positiveBends X X _ _ zig zig hclos
  set R := frobeniusCup d m η with hR
  have hJ := (ω.j_unitary X X).1
  let y : Fin (ω.n (X ⊗ X)) → ℂ := fun r => ω.map R r ω.unitIdx
  have hE : ∀ (v : Matrix (Fin (ω.n X) × Fin (ω.n X)) (Fin 1) ℂ) r,
      (ω.J X X * v * ofEquiv (finCongr ω.unit_dim)) r ω.unitIdx = (ω.J X X *ᵥ fun ij => v ij 0) r := by
    intro v r
    have h0 : (0 : Fin 1) = (finCongr ω.unit_dim) ω.unitIdx := Subsingleton.elim _ _
    rw [Matrix.mul_apply, Fin.sum_univ_one, ofEquiv_apply]
    simp only [h0, ↓reduceIte, mul_one]
    rfl
  let v0 : Fin (ω.n X) × Fin (ω.n X) → ℂ := fun ij => w ij.2 ij.1
  have hy0 : y = ω.J X X *ᵥ v0 := funext fun r => by
    change ω.map R r ω.unitIdx = _
    rw [h1]
    exact hE _ r
  have hy1 : y = ω.J X X *ᵥ fun ij => w ij.1 ij.2 := funext fun r => by
    change ω.map R r ω.unitIdx = _
    rw [h2]
    exact hE _ r
  have Jinj : ∀ a b : Fin (ω.n X) × Fin (ω.n X) → ℂ, ω.J X X *ᵥ a = ω.J X X *ᵥ b → a = b := by
    intro a b h
    have := congrArg ((ω.J X X)ᴴ *ᵥ ·) h
    simpa only [mulVec_mulVec, hJ, one_mulVec] using this
  have hsym : ∀ i j, w i j = w j i := fun i j =>
    (congrFun (Jinj _ _ (hy1.symm.trans hy0)) (i, j))
  -- the cup is even
  have hev : (ω.γ X ⊗ₖ ω.γ X) *ᵥ v0 = v0 := by
    apply Jinj
    have e1 := ω.even R
    rw [ω.unit_even, Matrix.mul_one] at e1
    have e2 : ω.γ (X ⊗ X) *ᵥ y = y := funext fun r => by
      have := congrFun (congrFun e1 r) ω.unitIdx
      change (ω.γ (X ⊗ X) *ᵥ y) r = ω.map R r ω.unitIdx
      rw [this]
      rfl
    rw [mulVec_mulVec, ← (ω.J_even X X), ← mulVec_mulVec, ← hy0, e2, hy0]
  -- the super flip on the even cup
  have hG1 : (ω.γ X ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) *ᵥ v0 =
      ((1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ) ⊗ₖ ω.γ X) *ᵥ v0 := by
    conv_lhs => rw [← hev]
    rw [mulVec_mulVec, ← mul_kronecker_mul, ω.involution, Matrix.one_mul]
  have hSF : superFlipFin (ω.γ X) (ω.γ X) *ᵥ v0 =
      ofEquiv (Equiv.prodComm (Fin (ω.n X)) (Fin (ω.n X))) *ᵥ
        ((ω.γ X ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) *ᵥ v0) := by
    rw [superFlipFin, ← mulVec_mulVec]
    congr 1
    rw [smul_mulVec, sub_mulVec, add_mulVec, add_mulVec, one_mulVec, hev, ← hG1]
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  -- the loop as a pairing
  have hl : star y ⬝ᵥ (ω.map (β_ X X).hom *ᵥ y) = c := by
    have := congrArg (fun f => ω.map f ω.unitIdx ω.unitIdx) hloop
    simp only [ω.map_comp, map_smul, ω.map_id, ω.map_adjoint, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one] at this
    rw [← this]
    simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, y, Pi.star_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hβ : ω.map (β_ X X).hom *ᵥ y = ω.J X X *ᵥ (superFlipFin (ω.γ X) (ω.γ X) *ᵥ v0) := by
    rw [hy0, mulVec_mulVec, ω.braiding, ← mulVec_mulVec]
  rw [hβ, hy0] at hl
  change FinSuperStarAlgebra.inner (ω.J X X *ᵥ v0) (ω.J X X *ᵥ (superFlipFin (ω.γ X) (ω.γ X) *ᵥ v0)) = c
    at hl
  rw [inner_unitary _ hJ, hSF] at hl
  have hz : ofEquiv (Equiv.prodComm (Fin (ω.n X)) (Fin (ω.n X))) *ᵥ
      ((ω.γ X ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) *ᵥ v0) =
        fun ij => ∑ k, ω.γ X ij.2 k * w ij.1 k := by
    funext ⟨i, j⟩
    rw [ofEquiv_mulVec_apply]
    simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, mulVec, dotProduct,
      Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, v0, mul_ite, ite_mul, mul_one, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← hl, hz]
  simp only [FinSuperStarAlgebra.inner, dotProduct, Fintype.sum_prod_type, Pi.star_apply, v0]
  have key : ∀ j k, (wᴴ * w) j k = ∑ i, star (w i j) * w i k := fun j k => by
    simp [Matrix.mul_apply, conjTranspose_apply]
  have h3 : ∀ j k, (wᴴ * w) j k = if j = k then 1 else 0 := fun j k => by rw [wiso, Matrix.one_apply]
  rw [Matrix.trace]
  simp only [diag_apply]
  calc ∑ x, ω.γ X x x = ∑ j, ∑ k, ω.γ X j k * (wᴴ * w) j k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ j, ∑ i, ∑ k, ω.γ X j k * (star (w i j) * w i k) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [key, Finset.mul_sum]
        rw [Finset.sum_comm]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hsym j i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric
