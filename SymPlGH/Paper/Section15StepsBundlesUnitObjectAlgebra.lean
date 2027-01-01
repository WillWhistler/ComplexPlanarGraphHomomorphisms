module

public import SymPlGH.Paper.Section15StepsBundlesCrossRealised
public import SymPlGH.Paper.Section15HostAmbient
public import SymPlGH.Paper.Section15StepsBundlesBraidBlock

/-!
# Section 15.11, Lemma 15.58 ((11c) Products): the algebra of the unit through the passages

* `framePassage_tupCarrier_ones_vec`: **the constant vector of the tuples is passed literally by the lists**,
  `c (o ⊗ 𝟙) = 𝟙 ⊗ o` for the passage `c` of a list through the tuples;
* `unit_cross_of_compress`: **a vector that passes the string and the coarse numbers passes the second bundle**:
  if `R̲_{X,Z}` read through `z = c ρ_Z` is `R̲_{X,T_Z}` followed by `τ_X` (`bundleCross_compress_tau`), and `e`
  passes `T_Z` (`R̲_{X,T}(e ⊗ t) = t ⊗ e`) and the coarse numbers (`τ_X(o ⊗ e) = e ⊗ o`), then
  `R̲_{X,Z}(e ⊗ y) = y ⊗ e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Tuples

variable (F : CodeFamily Bool)

/-- **`c (o ⊗ 𝟙) = 𝟙 ⊗ o` for the passage `c` of a list through the tuples**: the constant vector of the tuples is
passed literally (`tupCable_ones`). -/
theorem framePassage_tupCarrier_ones_vec {N M : ℕ} (w' : Fin N → Bool) (w : Fin M → Bool) (o : F.Tup w → ℂ) :
    F.framePassage (tupCarrier F w') w *ᵥ (fun p => o p.1 * 1) = fun p => 1 * o p.2 := by
  funext ⟨y, r⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_one, one_mul]
  have h : ∀ a, ∑ y', F.framePassage (tupCarrier F w') w (y, r) (a, y') = if r = a then 1 else 0 := by
    intro a
    have e := congrFun (tupCable_ones F w' w r a) y
    simp only [Matrix.mulVec, dotProduct, mul_one] at e
    rw [show (∑ y', F.framePassage (tupCarrier F w') w (y, r) (a, y')) =
      ∑ y', cableBlocks (fun i => (tupCarrier F w').pass (w i)) r a y y' from rfl, e]
    split_ifs <;> simp
  simp only [← Finset.sum_mul, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Tuples

section Compress

variable {T G X Z : Type} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z]

theorem compressL_mulVec_apply (τ : Matrix (X × G) (G × X) ℂ) (z : Matrix (T × G) Z ℂ) (f : Z × X → ℂ)
    (t : T) (x : X) (o : G) :
    ((((1 : Matrix T T ℂ) ⊗ₖ τ) * (z ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc T G X).symm id) *ᵥ f) (t, (x, o)) =
      ∑ o', ∑ x', τ (x, o) (o', x') * ∑ y, z (t, o') y * f (y, x') := by
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, id]
  rw [Finset.sum_eq_single t (fun b _ hb => Finset.sum_eq_zero fun o' _ => Finset.sum_eq_zero fun x' _ => by
    simp [Ne.symm hb]) (by simp)]
  simp only [if_true, one_mul]
  refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun x' _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem compressR_mulVec_apply (p : Matrix (T × X) (X × T) ℂ) (z : Matrix (T × G) Z ℂ) (f : X × Z → ℂ)
    (t : T) (x : X) (o : G) :
    (((p ⊗ₖ (1 : Matrix G G ℂ)).submatrix (Equiv.prodAssoc T X G).symm (Equiv.prodAssoc X T G).symm *
        ((1 : Matrix X X ℂ) ⊗ₖ z)) *ᵥ f) (t, (x, o)) =
      ∑ x', ∑ t', p (t, x) (x', t') * ∑ y, z (t', o) y * f (x', y) := by
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

/-- **A vector that passes the string and the coarse numbers passes the second bundle.** -/
theorem unit_cross_of_compress (C : Matrix (Z × X) (X × Z) ℂ) (τ : Matrix (X × G) (G × X) ℂ)
    (z : Matrix (T × G) Z ℂ) (p : Matrix (T × X) (X × T) ℂ) (e : X → ℂ) {ν : ℂ} (hν : ν ≠ 0)
    (hz : zᴴ * z = ν • 1) (hτu : τᴴ * τ = 1)
    (hS : ((1 : Matrix T T ℂ) ⊗ₖ τ) * (z ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc T G X).symm id * C =
      (p ⊗ₖ (1 : Matrix G G ℂ)).submatrix (Equiv.prodAssoc T X G).symm (Equiv.prodAssoc X T G).symm *
        ((1 : Matrix X X ℂ) ⊗ₖ z))
    (hp : ∀ s : T → ℂ, p *ᵥ (fun q => e q.1 * s q.2) = fun q => s q.1 * e q.2)
    (hτ : ∀ o : G → ℂ, τ *ᵥ (fun q => o q.1 * e q.2) = fun q => e q.1 * o q.2) (y : Z → ℂ) :
    C *ᵥ (fun q => e q.1 * y q.2) = fun q => y q.1 * e q.2 := by
  set zy := z *ᵥ y with hzy
  have hR : ∀ t x o, ∑ x', ∑ t', p (t, x) (x', t') * ∑ y', z (t', o) y' * (e x' * y y') = zy (t, o) * e x := by
    intro t x o
    have h := congrFun (hp fun t' => zy (t', o)) (t, x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [hzy]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    ring
  have hL : ∀ t x o, ∑ o', ∑ x', τ (x, o) (o', x') * ∑ y', z (t, o') y' * (y y' * e x') = zy (t, o) * e x := by
    intro t x o
    have h := congrFun (hτ fun o' => zy (t, o')) (x, o)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] at h
    rw [mul_comm, ← h]
    refine Finset.sum_congr rfl fun o' _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [hzy]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    ring
  -- `(1 ⊗ τ)(z ⊗ 1)` is injective
  set A := ((1 : Matrix T T ℂ) ⊗ₖ τ) * (z ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc T G X).symm id with hA
  have hAA : Aᴴ * A = ν • 1 := by
    rw [hA, conjTranspose_mul,
      show ∀ (B1 : Matrix (T × (G × X)) (Z × X) ℂ) (B2 : Matrix (T × (X × G)) (T × (G × X)) ℂ),
        B1ᴴ * B2ᴴ * (B2 * B1) = B1ᴴ * (B2ᴴ * B2) * B1 from fun B1 B2 => by simp only [Matrix.mul_assoc],
      conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hτu, Matrix.one_mul, one_kronecker_one, Matrix.mul_one, conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv (e₂ := (Equiv.prodAssoc T G X).symm), Matrix.submatrix_id_id, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, hz, Matrix.mul_one, smul_kronecker, one_kronecker_one]
  have hAw : A *ᵥ (C *ᵥ (fun q : X × Z => e q.1 * y q.2)) = A *ᵥ (fun q : Z × X => y q.1 * e q.2) := by
    funext ⟨t, ⟨x, o⟩⟩
    have h1 := congrFun (congrArg (fun Mm => Mm *ᵥ (fun q : X × Z => e q.1 * y q.2)) hS) (t, (x, o))
    simp only at h1
    rw [← Matrix.mulVec_mulVec] at h1
    rw [h1, compressR_mulVec_apply, hR, hA, compressL_mulVec_apply, hL]
  have hcancel : ∀ v₁ v₂ : Z × X → ℂ, A *ᵥ v₁ = A *ᵥ v₂ → v₁ = v₂ := by
    intro v₁ v₂ h
    have h2 := congrArg (fun v => Aᴴ *ᵥ v) h
    simp only [Matrix.mulVec_mulVec, hAA, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    funext q
    have := congrFun h2 q
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hν this
  exact hcancel _ _ hAw

end Compress

end SymPlGH.Paper.Section15Steps
