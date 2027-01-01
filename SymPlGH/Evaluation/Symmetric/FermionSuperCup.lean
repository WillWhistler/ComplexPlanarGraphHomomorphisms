module

public import SymPlGH.Evaluation.Symmetric.FermionSuperPoints

/-!
# The cup coordinates of a standard super coordinate algebra are unitary

See Lemmas 15.17, 17.16 and 17.19: the counit is a trace by the unitarity of the coordinates of the cup.

For coefficients `M`, `e` of a product and a unit on even and odd points whose rescaled coordinates `s M`, `s⁻¹ e`
form a special dagger Frobenius matrix algebra with unit of squared norm the dimension (`hn`, the standardness of
the cup), the star matrix `S` of the algebra is symmetric and `S S̄ = 1` (`frobSt_symm_of_unitNorm`,
`frobSt_mul_conj`). The cup coordinates `C(a, b) = Σ_i e_i M̄(a, b, i)` are `S` up to the unimodular factor `s̄ / s`
(`cupCoeff_eq_frobSt`), so they form a unitary matrix (`cupCoeff_unitary`), block diagonal for the parity: its blocks
on the even and on the odd points are unitary (`cupCoeff_unitary_even`, `cupCoeff_unitary_odd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric

open Matrix
open SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar

variable {m m' n : ℕ}

/-- **The cup coordinates** `C(a, b) = Σ_i e_i M̄(a, b, i)`. -/
def cupCoeff (M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ) (e : Fin m ⊕ Fin m' → ℂ)
    (a b : Fin m ⊕ Fin m') : ℂ :=
  ∑ i, e i * star (M a b i)

variable {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}

/-- The cup coordinates are the entries of the star matrix up to `s̄ / s`. -/
theorem cupCoeff_eq_frobSt (a b : Fin m ⊕ Fin m') :
    frobSt (Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
        (fun k => s⁻¹ * e (eqv.symm k)) (eqv b) (eqv a) = (star s * s⁻¹) * cupCoeff M e a b := by
  rw [← cup_eq_frobSt]
  simp only [mulVec, dotProduct, conjTranspose_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [SuperPoints.sum_fin_equiv eqv, cupCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply, star_mul']
  ring

variable (laws : SpecialDaggerFrobeniusMatrix
    (Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
    (colOf fun k => s⁻¹ * e (eqv.symm k)) 1)
  (hn : star (fun k => s⁻¹ * e (eqv.symm k)) ⬝ᵥ (fun k => s⁻¹ * e (eqv.symm k)) = n)

include laws hn in
/-- **The cup coordinates of a standard super coordinate algebra are unitary.** -/
theorem cupCoeff_unitary (hs : s ≠ 0) (b n' : Fin m ⊕ Fin m') :
    ∑ a, cupCoeff M e a b * star (cupCoeff M e a n') = if n' = b then 1 else 0 := by
  set S := frobSt (Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
    (fun k => s⁻¹ * e (eqv.symm k)) with hS
  have ht : star s * s⁻¹ ≠ 0 := mul_ne_zero (star_ne_zero.mpr hs) (inv_ne_zero hs)
  have hC : ∀ a c, cupCoeff M e a c = (star s * s⁻¹)⁻¹ * S (eqv c) (eqv a) := fun a c => by
    rw [hS, cupCoeff_eq_frobSt eqv a c, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  have htt : (star s * s⁻¹)⁻¹ * star ((star s * s⁻¹)⁻¹) = 1 := by
    have hs' : star s ≠ 0 := star_ne_zero.mpr hs
    rw [star_inv₀, star_mul', star_star, star_inv₀]
    field_simp
  have hU : ∀ x y : Fin n, ∑ c, S x c * star (S y c) = if x = y then 1 else 0 := fun x y => by
    have h := congrFun (congrFun (frobSt_mul_conj laws) x) y
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.map_apply, frobSt_symm_of_unitNorm laws hn c y]
  calc ∑ a, cupCoeff M e a b * star (cupCoeff M e a n')
      = (star s * s⁻¹)⁻¹ * star ((star s * s⁻¹)⁻¹) *
          ∑ a, S (eqv b) (eqv a) * star (S (eqv n') (eqv a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hC, hC, star_mul']
        ring
    _ = if n' = b then 1 else 0 := by
        rw [htt, one_mul, ← SuperPoints.sum_fin_equiv eqv (fun c => S (eqv b) c * star (S (eqv n') c)), hU]
        exact if_congr (eqv.injective.eq_iff.trans eq_comm) rfl rfl

include laws hn in
/-- **The cup coordinates on the even points are unitary** (`hCe`), for coefficients vanishing off the parities. -/
theorem cupCoeff_unitary_even (hs : s ≠ 0)
    (hM : M = GeneratedReading.frameM (fun i j k => M (.inl i) (.inl j) (.inl k))
      (fun i j k => M (.inl i) (.inr j) (.inr k)) (fun i j k => M (.inr i) (.inl j) (.inr k))
      (fun i j k => M (.inr i) (.inr j) (.inl k))) (hE : e = Sum.elim (fun i => e (.inl i)) 0) (b n' : Fin m) :
    ∑ a, cupCoeff M e (.inl a) (.inl b) * star (cupCoeff M e (.inl a) (.inl n')) = if n' = b then 1 else 0 := by
  have h := cupCoeff_unitary eqv laws hn hs (.inl b) (.inl n')
  rw [Fintype.sum_sum_type] at h
  have h0 : ∀ a : Fin m', cupCoeff M e (.inr a) (.inl b) = 0 := fun a => by
    rw [cupCoeff, hM, hE]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases i with i | i <;> simp [GeneratedReading.frameM]
  simp only [h0, zero_mul, Finset.sum_const_zero, add_zero, Sum.inl.injEq] at h
  exact h

include laws hn in
/-- **The cup coordinates on the odd points are unitary** (`hCo`), for coefficients vanishing off the parities. -/
theorem cupCoeff_unitary_odd (hs : s ≠ 0)
    (hM : M = GeneratedReading.frameM (fun i j k => M (.inl i) (.inl j) (.inl k))
      (fun i j k => M (.inl i) (.inr j) (.inr k)) (fun i j k => M (.inr i) (.inl j) (.inr k))
      (fun i j k => M (.inr i) (.inr j) (.inl k))) (hE : e = Sum.elim (fun i => e (.inl i)) 0) (b n' : Fin m') :
    ∑ a, cupCoeff M e (.inr a) (.inr b) * star (cupCoeff M e (.inr a) (.inr n')) = if n' = b then 1 else 0 := by
  have h := cupCoeff_unitary eqv laws hn hs (.inr b) (.inr n')
  rw [Fintype.sum_sum_type] at h
  have h0 : ∀ a : Fin m, cupCoeff M e (.inl a) (.inr b) = 0 := fun a => by
    rw [cupCoeff, hM, hE]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases i with i | i <;> simp [GeneratedReading.frameM]
  simp only [h0, zero_mul, Finset.sum_const_zero, zero_add, Sum.inr.injEq] at h
  exact h

end SymPlGH.Evaluation.Symmetric
