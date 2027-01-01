module

public import SymPlGH.Evaluation.Symmetric.FrobeniusStandard
public import SymPlGH.Algebra.SuperStar.CentreColumn

/-!
# The closure by the Frobenius cup is the trace in the fibre; the centre projection is idempotent

See Section 15.

For an algebra object `(X, m, η)` of a symmetric monoidal dagger category with a unitary super fibre `ω`:

* `UnitarySuperFibre.closure_eq_trace`: with the unit laws, the Frobenius law and equal positive closures of its
  cup `R = η m^†`, the closure `R (f ⊗ 1) R^†` of an endomorphism `f` is the ordinary trace of `ω(f)`. By the
  positive bends the cup reads as the ordinary cup `Σ_{ij} w_{ji} e_i ⊗ e_j` of a unitary `w`, so the closure
  reads `Σ_{ijk} conj(w_{ji}) ω(f)_{ik} w_{jk} = Σ_{ik} ω(f)_{ik} (w^† w)_{ik} = Tr ω(f)`;
* `UnitarySuperFibre.sepMor_comp_sepMor`, `UnitarySuperFibre.unit_comp_sepMor_eq`: for a special dagger Frobenius
  algebra whose unit has the standard norm, the separability morphism `Z = sepMor d m η` is idempotent and fixes
  the unit. In the fibre `Z` is the separability operator of the finite `*`-superalgebra read from `X`, which is
  idempotent and fixes the even centre (`FinSuperStarAlgebra.sep_mul_sep`, `sep_mulVec_evenCentral`), and the
  reading is faithful.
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

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d) {X : C} {m : X ⊗ X ⟶ X} {η : 𝟙_ C ⟶ X}

/-- **The closure by the Frobenius cup is the trace in the fibre** (Section 15): for an algebra
object with the unit laws, the Frobenius law and equal positive closures of its cup `R`, the closure
`R (f ⊗ 1) R^†` of an endomorphism `f` is `Tr ω(f)`. -/
theorem closure_eq_trace
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m)
    (hclos : ∀ f : X ⟶ X, frobeniusCup d m η ≫ (X ◁ f) ≫ d.adjoint (frobeniusCup d m η) =
      frobeniusCup d m η ≫ (f ▷ X) ≫ d.adjoint (frobeniusCup d m η)) (f : X ⟶ X) :
    frobeniusCup d m η ≫ (f ▷ X) ≫ d.adjoint (frobeniusCup d m η) = (ω.map f).trace • 𝟙 (𝟙_ C) := by
  have zig := frobeniusCup_zigzag d m η hunitL hunitR hfrob
  obtain ⟨w, wiso, -, h1, -⟩ := ω.positiveBends X X _ _ zig zig hclos
  have hJ := (ω.j_unitary X X).1
  let y : Fin (ω.n (X ⊗ X)) → ℂ := fun r => ω.map (frobeniusCup d m η) r ω.unitIdx
  have hE : ∀ (v : Matrix (Fin (ω.n X) × Fin (ω.n X)) (Fin 1) ℂ) r,
      (ω.J X X * v * ofEquiv (finCongr ω.unit_dim)) r ω.unitIdx = (ω.J X X *ᵥ fun ij => v ij 0) r := by
    intro v r
    have h0 : (0 : Fin 1) = (finCongr ω.unit_dim) ω.unitIdx := Subsingleton.elim _ _
    rw [Matrix.mul_apply, Fin.sum_univ_one, ofEquiv_apply]
    simp only [h0, ↓reduceIte, mul_one]
    rfl
  let v0 : Fin (ω.n X) × Fin (ω.n X) → ℂ := fun ij => w ij.2 ij.1
  have hy0 : y = ω.J X X *ᵥ v0 := funext fun r => by
    change ω.map (frobeniusCup d m η) r ω.unitIdx = _
    rw [h1]
    exact hE _ r
  -- the closure read at the unit index is the pairing of the cup with its image
  have hentry : ∀ M : Matrix (Fin (ω.n (X ⊗ X))) (Fin (ω.n (X ⊗ X))) ℂ,
      ((ω.map (frobeniusCup d m η))ᴴ * M * ω.map (frobeniusCup d m η)) ω.unitIdx ω.unitIdx =
        star y ⬝ᵥ (M *ᵥ y) := by
    intro M
    simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, y, Pi.star_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  have hv : (ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) *ᵥ v0 =
      fun ab => ∑ c, ω.map f ab.1 c * w ab.2 c := by
    funext ab
    obtain ⟨a, b⟩ := ab
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, v0, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h3 : ∀ j k, ∑ i, star (w i j) * w i k = if j = k then 1 else 0 := fun j k => by
    have := congrFun (congrFun wiso j) k
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  apply ω.injective
  ext i j
  have hi := ω.eq_unitIdx i
  have hj := ω.eq_unitIdx j
  subst hi hj
  rw [ω.map_comp, ω.map_comp, ω.map_adjoint, map_smul, ω.map_id, ω.map_whiskerRight_eq, hentry]
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  have hMy : (ω.J X X * (ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) * (ω.J X X)ᴴ) *ᵥ y =
      ω.J X X *ᵥ ((ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) *ᵥ v0) := by
    rw [hy0, mulVec_mulVec, Matrix.mul_assoc (ω.J X X * _) (ω.J X X)ᴴ (ω.J X X), hJ, Matrix.mul_one,
      ← mulVec_mulVec]
  rw [hMy, hy0]
  change FinSuperStarAlgebra.inner (ω.J X X *ᵥ v0)
    (ω.J X X *ᵥ ((ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) *ᵥ v0)) = _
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
        simp only [h3, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rfl

/-- **The centre projection of a standard special Frobenius algebra is idempotent and fixes the unit**
(Lemma 15.17): for a special dagger Frobenius algebra whose unit has squared norm the dimension of its fibre,
`Z Z = Z` and `η Z = η` for `Z = sepMor d m η`. -/
theorem sepMor_idem_unit
    (hassoc : (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m)
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hsp : d.adjoint m ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m)
    (hnorm : η ≫ d.adjoint η = (ω.n X : ℂ) • 𝟙 (𝟙_ C)) :
    sepMor d m η ≫ sepMor d m η = sepMor d m η ∧ η ≫ sepMor d m η = η := by
  have hclos := ω.closure_of_unitNorm hassoc hunitL hunitR hsp hfrob hnorm
  obtain ⟨F, hN, hm, hu, hγ⟩ := ω.exists_frobeniusReading_of_closure m η hassoc hunitL hunitR hsp hfrob hclos
  have hsep := ω.sep_eq_map_sepMor m η F hN hm hu hγ
  obtain ⟨N, γ, mB, uB, st, γ_invol, γ_herm, assoc, unit_left, unit_right, even, star_mul, star_star,
    star_even, trace, form⟩ := F
  dsimp only at hN hm hu hγ hsep
  subst hN
  simp only [Fin.cast_eq_self] at hm hu hγ hsep
  have em : mB = ω.map m * ω.J X X := by ext k ⟨i, j⟩; exact hm k i j
  have eu : uB = fun k => ω.map η k ω.unitIdx := funext hu
  subst em eu
  set F : FinSuperStarAlgebra := ⟨ω.n X, γ, ω.map m * ω.J X X, fun k => ω.map η k ω.unitIdx, st, γ_invol,
    γ_herm, assoc, unit_left, unit_right, even, star_mul, star_star, star_even, trace, form⟩ with hF
  have hZ : ω.map (sepMor d m η) = F.sep := by ext k l; exact (hsep k l).symm
  have hsp' : F.m * F.mᴴ = 1 := by
    change (ω.map m * ω.J X X) * (ω.map m * ω.J X X)ᴴ = 1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (ω.J X X), (ω.j_unitary X X).2, Matrix.one_mul,
      ← ω.map_adjoint, ← ω.map_comp, hsp, ω.map_id]
  refine ⟨ω.injective ?_, ω.injective ?_⟩
  · rw [ω.map_comp, hZ, FinSuperStarAlgebra.sep_mul_sep hsp']
  · have huc : F.EvenCentral F.u :=
      ⟨FinSuperStarAlgebra.γ_u, fun y => by rw [FinSuperStarAlgebra.one_mul', FinSuperStarAlgebra.mul_one']⟩
    have hfix := FinSuperStarAlgebra.sep_mulVec_evenCentral hsp' huc
    rw [ω.map_comp, hZ]
    ext k j
    have hj := ω.eq_unitIdx j
    subst hj
    rw [Matrix.mul_apply]
    exact congrFun hfix k

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric
