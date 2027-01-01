module

public import SymPlGH.Evaluation.Symmetric.FrobeniusTrace

/-!
# The standardness lemma: a unit of squared norm the dimension makes the counit a trace

See Section 17.

For a special dagger Frobenius matrix algebra `(M, u)` on `ℂ^n` let `S` be the matrix of the star
`x* = (L_x)ᴴ u` (`frobSt`). Then
* `S S̄ = 1` (the star is an involution), and the cup `Mᴴ u` has coefficients `(Mᴴ u)(a, b) = S b a`;
* `Σ |S a b|² = ‖Mᴴ u‖² = ‖u‖²` (specialness) and `Σ S a b · conj (S b a) = tr (S S̄) = n`;
* hence `Σ |S a b - S b a|² = 2 (‖u‖² - n)`. So `‖u‖² ≥ n`, and `‖u‖² = n` exactly when the cup is
  symmetric, that is when the counit `⟨u, ·⟩` is an ordinary trace (`frob_trace_of_unitNorm`).
No block decomposition is used. In a super fibre the hypothesis reads `η ≫ η^† = n · 1` with `n` the
fibre dimension (`UnitarySuperFibre.trace_of_unitNorm`); with the faithfulness of the fibre it gives
the equality of the two positive closures of the Frobenius cup (`UnitarySuperFibre.closure_of_trace`,
`closure_of_unitNorm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperStar

open Matrix SymPlGH.CopyPartition
open scoped BigOperators Kronecker

variable {n : ℕ} (M : Matrix (Fin n) (Fin n × Fin n) ℂ) (u : Fin n → ℂ)

/-- The counit read against a product is the pairing with the conjugated cup `Mᴴ u`. -/
theorem counit_mulVec_eq (v : Fin n × Fin n → ℂ) :
    star u ⬝ᵥ (M *ᵥ v) = ∑ r, star ((Mᴴ *ᵥ u) r) * v r := by
  simp only [dotProduct, mulVec, conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- The cup coefficients are the entries of the star matrix. -/
theorem cup_eq_frobSt (a b : Fin n) : (Mᴴ *ᵥ u) (a, b) = frobSt M u b a := by
  simp only [frobSt, Matrix.of_apply, frobStar, mulVec, dotProduct, conjTranspose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  have h2 : leftOf M (Pi.single a 1) k b = (leftOf M (Pi.single a 1) *ᵥ Pi.single b 1) k := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [h2, leftAction_mulVec]
  simp [mulVec, dotProduct, vecTensor, Fintype.sum_prod_type, Pi.single_apply]

variable {M u}
variable (laws : SpecialDaggerFrobeniusMatrix M (colOf u) 1)

include laws

/-- The standard matrix is unitary in the conjugate sense. -/
theorem frobSt_mul_conj : frobSt M u * (frobSt M u).map star = 1 := by
  refine FinSuperStarAlgebra.mat_ext_mulVec fun x => ?_
  have h := frob_star_star M u laws x
  rw [frobStar_eq, frobStar_eq] at h
  rw [one_mulVec, ← mulVec_mulVec]
  convert h using 2
  funext i
  simp [mulVec, dotProduct, star_sum, Matrix.map_apply]

/-- A unitary matrix preserves the norm of the cup vector. -/
theorem cup_norm : star (Mᴴ *ᵥ u) ⬝ᵥ (Mᴴ *ᵥ u) = star u ⬝ᵥ u := by
  have hsp : M * Mᴴ = 1 := by simpa using laws.special
  rw [show star (Mᴴ *ᵥ u) ⬝ᵥ (Mᴴ *ᵥ u) = ∑ r, star ((Mᴴ *ᵥ u) r) * (Mᴴ *ᵥ u) r from rfl,
    ← counit_mulVec_eq, mulVec_mulVec, hsp, one_mulVec]

/-- **The defect of symmetry of the cup is twice the excess of the unit norm over the dimension.** -/
theorem cup_asymmetry :
    ∑ a, ∑ b, (frobSt M u a b - frobSt M u b a) * star (frobSt M u a b - frobSt M u b a) =
      2 * (star u ⬝ᵥ u - n) := by
  set S := frobSt M u with hS
  have hnorm : ∑ a, ∑ b, S b a * star (S b a) = star u ⬝ᵥ u := by
    rw [← cup_norm laws]
    simp only [dotProduct, Fintype.sum_prod_type, cup_eq_frobSt, Pi.star_apply, hS]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hnorm' : ∑ a, ∑ b, S a b * star (S a b) = star u ⬝ᵥ u := by
    rw [← hnorm, Finset.sum_comm]
  have htr : ∑ a, ∑ b, S a b * star (S b a) = n := by
    have h := congrArg Matrix.trace (frobSt_mul_conj laws)
    rw [trace_one, Fintype.card_fin] at h
    rw [← h]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.map_apply, hS]
  have htr' : ∑ a, ∑ b, S b a * star (S a b) = n := by
    rw [← htr, Finset.sum_comm]
  have expand : ∀ a b, (S a b - S b a) * star (S a b - S b a) =
      S a b * star (S a b) + S b a * star (S b a) - S a b * star (S b a) - S b a * star (S a b) := by
    intro a b; rw [star_sub]; ring
  simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib, hnorm, hnorm', htr, htr']
  ring

/-- **Standardness**: if the squared norm of the unit is the dimension, the cup is symmetric. -/
theorem frobSt_symm_of_unitNorm (hn : star u ⬝ᵥ u = n) (a b : Fin n) :
    frobSt M u a b = frobSt M u b a := by
  have h := cup_asymmetry laws
  rw [hn, sub_self, mul_zero] at h
  have hz : ∀ z : ℂ, z * star z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    exact Complex.mul_conj z
  simp only [hz] at h
  simp only [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg
    fun b _ => Complex.normSq_nonneg _)).mp h a (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => Complex.normSq_nonneg _)).mp h1 b
    (Finset.mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h2)

/-- **The counit of a special dagger Frobenius matrix algebra whose unit has squared norm the
dimension is an ordinary trace** (Section 14, standardness lemma). -/
theorem frob_trace_of_unitNorm (hn : star u ⬝ᵥ u = n) (x y : Fin n → ℂ) :
    star u ⬝ᵥ (M *ᵥ vecTensor x y) = star u ⬝ᵥ (M *ᵥ vecTensor y x) := by
  rw [counit_mulVec_eq, counit_mulVec_eq]
  simp only [Fintype.sum_prod_type, vecTensor, cup_eq_frobSt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [frobSt_symm_of_unitNorm laws hn a b]
  ring

end SymPlGH.Algebra.SuperStar

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix OrderedCoordinateMatrix SymPlGH.CompactOpening
open SymPlGH.Algebra.SuperStar
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace UnitarySuperFibre

variable {d : MonoidalDagger C} (ω : UnitarySuperFibre C d) {X : C} (m : X ⊗ X ⟶ X)
  (η : 𝟙_ C ⟶ X)

/-- The squared norm of the unit read in the fibre. -/
theorem unitNorm_reading {c : ℂ} (hnorm : η ≫ d.adjoint η = c • 𝟙 (𝟙_ C)) :
    star (ω.unitVec η) ⬝ᵥ ω.unitVec η = c := by
  have h := congrFun (congrFun (congrArg ω.map hnorm) ω.unitIdx) ω.unitIdx
  rw [ω.map_comp, ω.map_adjoint, map_smul, ω.map_id] at h
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
    mul_one] at h
  rw [← h]
  rfl

/-- The fibre of `X ◁ f` is `1 ⊗ₖ ω.map f` conjugated by the tensor isometry `ω.J X X`. -/
theorem map_whiskerLeft_eq (f : X ⟶ X) :
    ω.map (X ◁ f) = ω.J X X * ((1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ) ⊗ₖ ω.map f) *
      (ω.J X X)ᴴ := by
  have h := ω.j_natural (𝟙 X) f
  rw [id_tensorHom, ω.map_id] at h
  rw [← h, Matrix.mul_assoc, (ω.j_unitary X X).2, Matrix.mul_one]

/-- The fibre of `f ▷ X` is `ω.map f ⊗ₖ 1` conjugated by the tensor isometry `ω.J X X`. -/
theorem map_whiskerRight_eq (f : X ⟶ X) :
    ω.map (f ▷ X) = ω.J X X * (ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) *
      (ω.J X X)ᴴ := by
  have h := ω.j_natural f (𝟙 X)
  rw [tensorHom_id, ω.map_id] at h
  rw [← h, Matrix.mul_assoc, (ω.j_unitary X X).2, Matrix.mul_one]

variable {m η}

/-- **Standardness in the fibre**: a special dagger Frobenius algebra object whose unit has squared
norm the fibre dimension has an ordinary trace as counit (Sections 14 and 15). -/
theorem trace_of_unitNorm
    (hassoc : (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m)
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hsp : d.adjoint m ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m)
    (hnorm : η ≫ d.adjoint η = (ω.n X : ℂ) • 𝟙 (𝟙_ C)) :
    ∀ x y, star (ω.unitVec η) ⬝ᵥ ((ω.map m * ω.J X X) *ᵥ vecTensor x y) =
      star (ω.unitVec η) ⬝ᵥ ((ω.map m * ω.J X X) *ᵥ vecTensor y x) :=
  frob_trace_of_unitNorm (ω.specialDaggerFrobenius_reading m η hassoc hunitL hunitR hsp hfrob)
    (ω.unitNorm_reading η hnorm)

/-- **Standardness gives the equality of the two positive closures of the Frobenius cup**
(Section 15). -/
theorem closure_of_unitNorm
    (hassoc : (m ▷ X) ≫ m = (α_ X X X).hom ≫ (X ◁ m) ≫ m)
    (hunitL : (λ_ X).inv ≫ (η ▷ X) ≫ m = 𝟙 X) (hunitR : (ρ_ X).inv ≫ (X ◁ η) ≫ m = 𝟙 X)
    (hsp : d.adjoint m ≫ m = 𝟙 X)
    (hfrob : (X ◁ d.adjoint m) ≫ (α_ X X X).inv ≫ (m ▷ X) = m ≫ d.adjoint m)
    (hnorm : η ≫ d.adjoint η = (ω.n X : ℂ) • 𝟙 (𝟙_ C)) (f : X ⟶ X) :
    frobeniusCup d m η ≫ (X ◁ f) ≫ d.adjoint (frobeniusCup d m η) =
      frobeniusCup d m η ≫ (f ▷ X) ≫ d.adjoint (frobeniusCup d m η) := by
  have laws := ω.specialDaggerFrobenius_reading m η hassoc hunitL hunitR hsp hfrob
  have hn := ω.unitNorm_reading η hnorm
  set M := ω.map m * ω.J X X with hM
  set V := Mᴴ * ω.map η with hV
  have hcup : ω.map (frobeniusCup d m η) = ω.J X X * V := by
    rw [hV, ← ω.conjTranspose_J_map_frobeniusCup, ← Matrix.mul_assoc, (ω.j_unitary X X).2,
      Matrix.one_mul]
  have hVs : ∀ a b i, V (a, b) i = V (b, a) i := by
    intro a b i
    have hi := ω.eq_unitIdx i
    subst hi
    have e : ∀ r, V r ω.unitIdx = (Mᴴ *ᵥ ω.unitVec η) r := fun r => by
      simp only [hV, Matrix.mul_apply, mulVec, dotProduct, unitVec]
    rw [e, e, cup_eq_frobSt, cup_eq_frobSt, frobSt_symm_of_unitNorm laws hn]
  have side : ∀ K : Matrix (Fin (ω.n X) × Fin (ω.n X)) (Fin (ω.n X) × Fin (ω.n X)) ℂ,
      ω.map (d.adjoint (frobeniusCup d m η)) * (ω.J X X * K * (ω.J X X)ᴴ) *
        ω.map (frobeniusCup d m η) = Vᴴ * K * V := by
    intro K
    rw [ω.map_adjoint, hcup, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ω.J X X)ᴴ (ω.J X X), (ω.j_unitary X X).1, Matrix.one_mul,
      ← Matrix.mul_assoc (ω.J X X)ᴴ (ω.J X X), (ω.j_unitary X X).1, Matrix.one_mul]
  have hL : ∀ a b j, (((1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ) ⊗ₖ ω.map f) * V) (a, b) j =
      ∑ c, ω.map f b c * V (a, c) j := by
    intro a b j
    simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul]
  have hR : ∀ a b j, ((ω.map f ⊗ₖ (1 : Matrix (Fin (ω.n X)) (Fin (ω.n X)) ℂ)) * V) (a, b) j =
      ∑ c, ω.map f a c * V (c, b) j := by
    intro a b j
    simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul]
  apply ω.injective
  simp only [ω.map_comp]
  rw [map_whiskerLeft_eq, map_whiskerRight_eq]
  simp only [Matrix.mul_assoc] at side ⊢
  rw [side, side]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, hL, hR, conjTranspose_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hVs b a]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun c _ => by rw [hVs c a]

end UnitarySuperFibre

end SymPlGH.Evaluation.Symmetric
