module

public import SymPlGH.Paper.Section15StepsBundlesUnitObjectAlgebra

/-!
# Lemma 15.58 (vi): a map of carriers passes the second bundle

The algebra of the step "`α ↦ α · u̲` commutes with the passages through the bundles": if the passage `R̲_{X,Z}` read
through `z = c ρ_Z` is `R̲_{X,T_Z}` followed by `τ_X` (`bundleCross_compress_tau`), a map `e` from the tuples carries
the passage of the coarse numbers through the string `T_Z` to `R̲_{X,T_Z}` and their passage `c` through the tuples to
`τ_X`, `z` carries `τ_Z` to the passage through `T_Z` and the tuples, and `c² = 1`, then
`R̲_{X,Z} (e(α) ⊗ y) = (1 ⊗ e)(τ_Z (α ⊗ y))` (`cross_map_of_compress`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Compress

variable {T G X Z : Type} [Fintype T] [DecidableEq T] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z]

theorem one_kron_mulVec_applyE {A B C : Type} [Fintype B] [DecidableEq A] [Fintype A] (e : Matrix C B ℂ)
    (w : A × B → ℂ) (a : A) (x : C) :
    (((1 : Matrix A A ℂ) ⊗ₖ e) *ᵥ w) (a, x) = ∑ g, e x g * w (a, g) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem kron_one_mulVec_applyE {A B C : Type} [Fintype B] [DecidableEq A] [Fintype A] (e : Matrix C B ℂ)
    (w : B × A → ℂ) (x : C) (a : A) :
    ((e ⊗ₖ (1 : Matrix A A ℂ)) *ᵥ w) (x, a) = ∑ g, e x g * w (g, a) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **A map of carriers passes the second bundle** (the algebra of Lemma 15.58 (vi)). -/
theorem cross_map_of_compress (C : Matrix (Z × X) (X × Z) ℂ) (τ : Matrix (X × G) (G × X) ℂ)
    (τZ : Matrix (Z × G) (G × Z) ℂ) (z : Matrix (T × G) Z ℂ) (p : Matrix (T × X) (X × T) ℂ) (e : Matrix X G ℂ)
    (c : Matrix (G × G) (G × G) ℂ) (Fr : Matrix (T × G) (G × T) ℂ) {ν : ℂ} (hν : ν ≠ 0)
    (hz : zᴴ * z = ν • 1) (hτu : τᴴ * τ = 1)
    (hS : ((1 : Matrix T T ℂ) ⊗ₖ τ) * (z ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc T G X).symm id * C =
      (p ⊗ₖ (1 : Matrix G G ℂ)).submatrix (Equiv.prodAssoc T X G).symm (Equiv.prodAssoc X T G).symm *
        ((1 : Matrix X X ℂ) ⊗ₖ z))
    (hp : p * (e ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ e) * Fr)
    (hτ : τ * ((1 : Matrix G G ℂ) ⊗ₖ e) = (e ⊗ₖ (1 : Matrix G G ℂ)) * c)
    (hZ : ∀ (α : G → ℂ) (y : Z → ℂ) (t : T),
      (fun q : G × G => ((z ⊗ₖ (1 : Matrix G G ℂ)) *ᵥ (τZ *ᵥ fun r => α r.1 * y r.2)) ((t, q.1), q.2)) =
        c *ᵥ fun q => (Fr *ᵥ fun r => α r.1 * (z *ᵥ y) (r.2, q.2)) (t, q.1))
    (hcc : c * c = 1) (α : G → ℂ) (y : Z → ℂ) :
    C *ᵥ (fun q => (e *ᵥ α) q.1 * y q.2) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ e) *ᵥ (τZ *ᵥ fun q => α q.1 * y q.2) := by
  set A := ((1 : Matrix T T ℂ) ⊗ₖ τ) * (z ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc T G X).symm id with hA
  have hAA : Aᴴ * A = ν • 1 := by
    rw [hA, conjTranspose_mul,
      show ∀ (B1 : Matrix (T × (G × X)) (Z × X) ℂ) (B2 : Matrix (T × (X × G)) (T × (G × X)) ℂ),
        B1ᴴ * B2ᴴ * (B2 * B1) = B1ᴴ * (B2ᴴ * B2) * B1 from fun B1 B2 => by simp only [Matrix.mul_assoc],
      conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, hτu, Matrix.one_mul, one_kronecker_one, Matrix.mul_one, conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv (e₂ := (Equiv.prodAssoc T G X).symm), Matrix.submatrix_id_id, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, hz, Matrix.mul_one, smul_kronecker, one_kronecker_one]
  have hcancel : ∀ v₁ v₂ : Z × X → ℂ, A *ᵥ v₁ = A *ᵥ v₂ → v₁ = v₂ := by
    intro v₁ v₂ h
    have h2 := congrArg (fun v => Aᴴ *ᵥ v) h
    simp only [Matrix.mulVec_mulVec, hAA, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    funext q
    have := congrFun h2 q
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hν this
  -- `e` carries the passage of the tuples through the string
  have hpv : ∀ s : T → ℂ, p *ᵥ (fun r => (e *ᵥ α) r.1 * s r.2) =
      ((1 : Matrix T T ℂ) ⊗ₖ e) *ᵥ (Fr *ᵥ fun r => α r.1 * s r.2) := by
    intro s
    have k := kron_mulVec_prod e (1 : Matrix T T ℂ) α s
    rw [Matrix.one_mulVec] at k
    rw [← k, Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec]
  set τv := τZ *ᵥ fun q => α q.1 * y q.2 with hτv
  apply hcancel
  funext ⟨t, ⟨x, o⟩⟩
  -- the left side, through `hS`
  have h1 := congrFun (congrArg (fun Mm => Mm *ᵥ (fun q : X × Z => (e *ᵥ α) q.1 * y q.2)) hS) (t, (x, o))
  simp only at h1
  rw [← Matrix.mulVec_mulVec] at h1
  rw [h1, compressR_mulVec_apply, hA, compressL_mulVec_apply]
  have L1 : ∑ x', ∑ t', p (t, x) (x', t') * ∑ y', z (t', o) y' * ((e *ᵥ α) x' * y y') =
      (p *ᵥ fun r => (e *ᵥ α) r.1 * (z *ᵥ y) (r.2, o)) (t, x) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y' _ => by ring
  rw [L1]
  refine (congrFun (hpv fun t' => (z *ᵥ y) (t', o)) (t, x)).trans ?_
  refine (one_kron_mulVec_applyE _ _ _ _).trans ?_
  -- the right side, through `τ_X (1 ⊗ e) = (e ⊗ 1) c`, `hZ` and `c² = 1`
  set Wt : G × G → ℂ := fun q => ((z ⊗ₖ (1 : Matrix G G ℂ)) *ᵥ τv) ((t, q.1), q.2) with hWt
  have R1 : ∀ o' x', ∑ y', z (t, o') y' * (((1 : Matrix Z Z ℂ) ⊗ₖ e) *ᵥ τv) (y', x') =
      (((1 : Matrix G G ℂ) ⊗ₖ e) *ᵥ Wt) (o', x') := by
    intro o' x'
    rw [one_kron_mulVec_applyE]
    simp only [hWt, one_kron_mulVec_applyE, kron_one_mulVec_applyE]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y' _ => by ring
  have R2 : ∑ o', ∑ x', τ (x, o) (o', x') * ∑ y', z (t, o') y' * (((1 : Matrix Z Z ℂ) ⊗ₖ e) *ᵥ τv) (y', x') =
      ((τ * ((1 : Matrix G G ℂ) ⊗ₖ e)) *ᵥ Wt) (x, o) := by
    rw [← Matrix.mulVec_mulVec]
    simp only [R1]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hW : Wt = c *ᵥ fun q => (Fr *ᵥ fun r => α r.1 * (z *ᵥ y) (r.2, q.2)) (t, q.1) := hZ α y t
  have R3 : ((τ * ((1 : Matrix G G ℂ) ⊗ₖ e)) *ᵥ Wt) (x, o) =
      ∑ g, e x g * (Fr *ᵥ fun r => α r.1 * (z *ᵥ y) (r.2, o)) (t, g) := by
    have e1 : (τ * ((1 : Matrix G G ℂ) ⊗ₖ e)) *ᵥ Wt =
        (e ⊗ₖ (1 : Matrix G G ℂ)) *ᵥ fun q => (Fr *ᵥ fun r => α r.1 * (z *ᵥ y) (r.2, q.2)) (t, q.1) := by
      rw [hτ, hW, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ c c, hcc, Matrix.one_mulVec]
    rw [e1, kron_one_mulVec_applyE]
  exact (R2.trans R3).symm

end Compress

/-- Five sums in another order. -/
theorem sum5_permE {A B C E H : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype H]
    (f : A → B → C → E → H → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ e, ∑ h, f a b c e h = ∑ h, ∑ c, ∑ a, ∑ b, ∑ e, f a b c e h := by
  calc _ = ∑ a, ∑ b, ∑ c, ∑ h, ∑ e, f a b c e h :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
          Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ h, ∑ c, ∑ e, f a b c e h :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ h, ∑ b, ∑ c, ∑ e, f a b c e h := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ h, ∑ a, ∑ b, ∑ c, ∑ e, f a b c e h := Finset.sum_comm
    _ = ∑ h, ∑ a, ∑ c, ∑ b, ∑ e, f a b c e h :=
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun h _ => Finset.sum_comm

end SymPlGH.Paper.Section15Steps
