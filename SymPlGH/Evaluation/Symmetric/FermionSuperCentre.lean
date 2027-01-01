module

public import SymPlGH.Evaluation.Symmetric.FermionSuperCup
public import SymPlGH.Algebra.SuperStar.SwapSeparability
public import SymPlGH.Evaluation.Symmetric.CentreUnitNorm

/-!
# The centre projection kills the odd points of a standard super coordinate algebra

See Lemmas 15.17, 17.16 and 17.19.

In a finite `*`-superalgebra the product after the flip after the parity on the first factor after the adjoint
product sends an odd element `z` to minus its image under the separability operator, `-Σ_b e_b z γ(e_b^*)`
(`m_swap_γ_mH_mulVec_of_odd`, the odd companion of `m_swap_mH_mulVec_of_even`). The separability operator lands in
the even centre, so this image has no odd coordinates. For the coefficients `M`, `e` of a product and a unit on even
and odd points whose rescaled coordinates form a standard special dagger Frobenius matrix algebra respecting the
parity, this is the cancellation of the coordinates of the centre projection on the odd points
(`oddCentre_cancels`). Conversely unitary cup coordinates on the even and the odd points give the unit its standard
norm (`unitNorm_of_cupCoeff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Algebra.SuperStar

open Matrix
open scoped BigOperators Kronecker

namespace FinSuperStarAlgebra

variable {A : FinSuperStarAlgebra}

/-- **The separability operator on an odd element** is `z ↦ ∑_b e_b z γ(e_b^*)`. -/
theorem sep_mulVec_of_odd {z : Fin A.N → ℂ} (hz : A.γ *ᵥ z = -z) :
    A.sep *ᵥ z = ∑ b, A.mul (Pi.single b 1) (A.mul z (A.γ *ᵥ A.sstar (Pi.single b 1))) := by
  rw [sep, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [regular_Φ_mulVec, hz, neg_mul, mul_neg, ← sub_eq_add_neg, ← mul_sub, ← mul_sub, ev_sub_od]

/-- **The product after the flip after the parity on the first factor after the adjoint product on an odd element**
is minus the separability operator Lemma 17.19. -/
theorem m_swap_γ_mH_mulVec_of_odd {z : Fin A.N → ℂ} (hz : A.γ *ᵥ z = -z) :
    A.m *ᵥ (OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin A.N) (Fin A.N)) *ᵥ
      ((A.γ ⊗ₖ (1 : Matrix (Fin A.N) (Fin A.N) ℂ)) *ᵥ (A.mᴴ *ᵥ z))) = -(A.sep *ᵥ z) := by
  rw [sep_mulVec_of_odd hz]
  funext k
  have hγz : ∀ x, A.γ *ᵥ A.mul z (A.sstar (Pi.single x 1)) = -A.mul z (A.γ *ᵥ A.sstar (Pi.single x 1)) :=
    fun x => by rw [γ_mul, hz, neg_mul]
  have hkr : ∀ (v : Fin A.N × Fin A.N → ℂ) (y x : Fin A.N),
      ((A.γ ⊗ₖ (1 : Matrix (Fin A.N) (Fin A.N) ℂ)) *ᵥ v) (y, x) = (A.γ *ᵥ fun y' => v (y', x)) y := by
    intro v y x
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  have hmh : ∀ x, (fun y' => (A.mᴴ *ᵥ z) (y', x)) = A.mul z (A.sstar (Pi.single x 1)) := fun x =>
    funext fun y' => by rw [mH_mulVec_apply, inner_mul_single]
  calc (A.m *ᵥ (OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin A.N) (Fin A.N)) *ᵥ
        ((A.γ ⊗ₖ (1 : Matrix (Fin A.N) (Fin A.N) ℂ)) *ᵥ (A.mᴴ *ᵥ z)))) k
      = ∑ x, ∑ y, A.m k (x, y) * (A.γ *ᵥ A.mul z (A.sstar (Pi.single x 1))) y := by
        rw [mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [prodComm_mulVec_apply, hkr, hmh]
    _ = (-∑ x, A.mul (Pi.single x 1) (A.mul z (A.γ *ᵥ A.sstar (Pi.single x 1)))) k := by
        rw [Pi.neg_apply, Finset.sum_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← mul_single_left_apply, hγz, mul_neg, Pi.neg_apply]

/-- **The separability operator has no odd coordinates.** -/
theorem sep_mulVec_odd_coord {z : Fin A.N → ℂ} {k : Fin A.N} (hk : A.γ *ᵥ Pi.single k 1 = -Pi.single k 1)
    (hγ : A.γᴴ = A.γ) : (A.sep *ᵥ z) k = 0 := by
  have he := (sep_evenCentral (A := A) z).1
  have h : (A.sep *ᵥ z) k = -(A.sep *ᵥ z) k := by
    calc (A.sep *ᵥ z) k = star (Pi.single k (1 : ℂ)) ⬝ᵥ (A.sep *ᵥ z) := by simp [dotProduct, Pi.single_apply]
      _ = star (Pi.single k (1 : ℂ)) ⬝ᵥ (A.γ *ᵥ (A.sep *ᵥ z)) := by rw [he]
      _ = star (A.γᴴ *ᵥ Pi.single k (1 : ℂ)) ⬝ᵥ (A.sep *ᵥ z) := by
          rw [Matrix.dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
      _ = -(A.sep *ᵥ z) k := by rw [hγ, hk, star_neg, neg_dotProduct]; simp [dotProduct, Pi.single_apply]
  linear_combination h / 2

end FinSuperStarAlgebra

end SymPlGH.Algebra.SuperStar

namespace SymPlGH.Evaluation.Symmetric

open Matrix
open SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar
open scoped Kronecker

variable {m m' n : ℕ}

/-- The entries of a matrix multiplied by a diagonal of parity signs are the original entries
    scaled by the signs. -/
theorem swapParity_entry (mt : Matrix (Fin n) (Fin n × Fin n) ℂ) (d : Fin n → ℂ) (j k : Fin n) :
    (mt *ᵥ (OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin n) (Fin n)) *ᵥ
      ((Matrix.diagonal d ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ (mtᴴ *ᵥ Pi.single j 1)))) k =
      ∑ x, ∑ y, mt k (x, y) * (d y * star (mt j (y, x))) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, diagonal_apply, Matrix.one_apply,
    conjTranspose_apply, Pi.single_apply, OrderedCoordinateMatrix.ofEquiv, ite_and]

variable {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ}

/-- The diagonal matrix of parity signs squares to the identity. -/
theorem sgnDiag_invol :
    Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k))) *
      Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k))) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  generalize eqv.symm k = x
  rcases x with i | i <;> simp [SymPlGH.Algebra.Super.sgn]

/-- The diagonal matrix of parity signs is Hermitian. -/
theorem sgnDiag_herm :
    (Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k))))ᴴ =
      Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k))) := by
  rw [diagonal_conjTranspose]
  congr 1
  funext k
  simp only [Pi.star_apply, SymPlGH.Algebra.Super.sgn]
  split_ifs <;> simp

/-- **The coordinates of the centre projection cancel on the odd points** (Lemma 17.19) for a standard special
dagger Frobenius matrix algebra of coordinates respecting the parity:
`Σ M̄(U_a W_b → W_j) M(W_b U_a → W_k) = Σ M̄(W_a U_b → W_j) M(U_b W_a → W_k)`. -/
theorem oddCentre_cancels (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix
      (Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
      (colOf fun k => s⁻¹ * e (eqv.symm k)) 1)
    (hn : star (fun k => s⁻¹ * e (eqv.symm k)) ⬝ᵥ (fun k => s⁻¹ * e (eqv.symm k)) = n)
    (hγM : Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k))) *
        Matrix.of (fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k)) =
      Matrix.of (fun k (ij : Fin n × Fin n) => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k)) *
        (Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k))) ⊗ₖ
          Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k)))))
    (hγu : Matrix.diagonal (fun k => SymPlGH.Algebra.Super.sgn (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k))) *ᵥ
        (fun k => s⁻¹ * e (eqv.symm k)) = fun k => s⁻¹ * e (eqv.symm k))
    (hM : M = GeneratedReading.frameM (fun i j k => M (.inl i) (.inl j) (.inl k))
      (fun i j k => M (.inl i) (.inr j) (.inr k)) (fun i j k => M (.inr i) (.inl j) (.inr k))
      (fun i j k => M (.inr i) (.inr j) (.inl k))) (j k : Fin m') :
    ∑ a, ∑ b, star (M (.inl a) (.inr b) (.inr j)) * M (.inr b) (.inl a) (.inr k) -
      ∑ a, ∑ b, star (M (.inr a) (.inl b) (.inr j)) * M (.inl b) (.inr a) (.inr k) = 0 := by
  let A := ofFrobenius _ _ _ laws (sgnDiag_invol eqv) (sgnDiag_herm eqv) hγM hγu
    (frob_trace_of_unitNorm laws hn)
  have hodd' : ∀ i : Fin m', Matrix.diagonal (fun k : Fin n => SymPlGH.Algebra.Super.sgn
      (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k))) *ᵥ Pi.single (eqv (.inr i)) 1 = -Pi.single (eqv (.inr i)) 1 :=
    fun i => by
      funext x
      rw [mulVec_diagonal]
      by_cases hx : x = eqv (.inr i)
      · subst hx
        simp [SymPlGH.Algebra.Super.sgn]
      · simp [Pi.single_apply, hx]
  have hodd : ∀ i : Fin m', A.γ *ᵥ Pi.single (eqv (.inr i)) 1 = -Pi.single (eqv (.inr i)) 1 := hodd'
  have h := congrFun (FinSuperStarAlgebra.m_swap_γ_mH_mulVec_of_odd (hodd j)) (eqv (.inr k))
  have h0 := FinSuperStarAlgebra.sep_mulVec_odd_coord (z := Pi.single (eqv (.inr j)) 1) (hodd k) A.γ_herm
  rw [show (-(A.sep *ᵥ Pi.single (eqv (.inr j)) 1)) (eqv (.inr k)) =
    -((A.sep *ᵥ Pi.single (eqv (.inr j)) 1) (eqv (.inr k))) from rfl, h0, neg_zero] at h
  change (Matrix.of (fun k (ij : Fin n × Fin n) => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k)) *ᵥ
    (OrderedCoordinateMatrix.ofEquiv (Equiv.prodComm (Fin n) (Fin n)) *ᵥ
      ((Matrix.diagonal (fun k : Fin n => SymPlGH.Algebra.Super.sgn (Sum.elim (0 : Fin m → ZMod 2) 1 (eqv.symm k))) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ((Matrix.of (fun k (ij : Fin n × Fin n) =>
          s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k)))ᴴ *ᵥ Pi.single (eqv (.inr j)) 1))))
    (eqv (.inr k)) = 0 at h
  rw [swapParity_entry, SuperPoints.sum_fin_equiv eqv] at h
  simp only [SuperPoints.sum_fin_equiv eqv, Matrix.of_apply, Equiv.symm_apply_apply] at h
  rw [hM] at h
  simp only [Fintype.sum_sum_type, GeneratedReading.frameM, Sum.elim_inl, Sum.elim_inr, zero_mul, mul_zero,
    star_zero, Finset.sum_const_zero, add_zero, zero_add, Pi.zero_apply, Pi.one_apply, SymPlGH.Algebra.Super.sgn,
    one_ne_zero, ite_false, ite_true, star_mul', one_mul, neg_one_mul, neg_mul, mul_neg, Finset.sum_neg_distrib] at h
  simp only [neg_zero, add_zero] at h
  have e1 : ∑ x, ∑ y, s * M (.inr x) (.inl y) (.inr k) * (star s * star (M (.inl y) (.inr x) (.inr j))) =
      s * star s * ∑ a, ∑ b, star (M (.inl a) (.inr b) (.inr j)) * M (.inr b) (.inl a) (.inr k) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ x, ∑ y, s * M (.inl x) (.inr y) (.inr k) * (star s * star (M (.inr y) (.inl x) (.inr j))) =
      s * star s * ∑ a, ∑ b, star (M (.inr a) (.inl b) (.inr j)) * M (.inl b) (.inr a) (.inr k) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e1, e2] at h
  have hss : s * star s ≠ 0 := mul_ne_zero hs (star_ne_zero.mpr hs)
  apply mul_left_cancel₀ hss
  rw [mul_zero, mul_sub]
  linear_combination h

/-- **Unitary cup coordinates on the even and the odd points give the unit its standard norm**: with the special law
of the rescaled coordinates, `|s⁻¹ e|² = n`. -/
theorem unitNorm_of_cupCoeff (hs : s ≠ 0)
    (hsp : (Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k) :
        Matrix (Fin n) (Fin n × Fin n) ℂ) * (Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2)
          (eqv.symm k) : Matrix (Fin n) (Fin n × Fin n) ℂ)ᴴ = 1)
    (hM : M = GeneratedReading.frameM (fun i j k => M (.inl i) (.inl j) (.inl k))
      (fun i j k => M (.inl i) (.inr j) (.inr k)) (fun i j k => M (.inr i) (.inl j) (.inr k))
      (fun i j k => M (.inr i) (.inr j) (.inl k))) (hE : e = Sum.elim (fun i => e (.inl i)) 0)
    (hCe : ∀ n' b : Fin m, ∑ a, cupCoeff M e (.inl a) (.inl b) * star (cupCoeff M e (.inl a) (.inl n')) =
      if n' = b then 1 else 0)
    (hCo : ∀ n' b : Fin m', ∑ a, cupCoeff M e (.inr a) (.inr b) * star (cupCoeff M e (.inr a) (.inr n')) =
      if n' = b then 1 else 0) :
    star (fun k => s⁻¹ * e (eqv.symm k)) ⬝ᵥ (fun k => s⁻¹ * e (eqv.symm k)) = n := by
  have hz : ∀ (a : Fin m') (b : Fin m), cupCoeff M e (.inr a) (.inl b) = 0 ∧ cupCoeff M e (.inl b) (.inr a) = 0 :=
    fun a b => by
      constructor <;>
      · rw [cupCoeff, hM, hE]
        refine Finset.sum_eq_zero fun i _ => ?_
        rcases i with i | i <;> simp [GeneratedReading.frameM]
  have hall : ∀ b n' : Fin m ⊕ Fin m', ∑ a, cupCoeff M e a b * star (cupCoeff M e a n') =
      if n' = b then 1 else 0 := by
    intro b n'
    rw [Fintype.sum_sum_type]
    have h1 : ∀ (a : Fin m') (b : Fin m), cupCoeff M e (.inr a) (.inl b) = 0 := fun a b => (hz a b).1
    have h2 : ∀ (a : Fin m') (b : Fin m), cupCoeff M e (.inl b) (.inr a) = 0 := fun a b => (hz a b).2
    rcases b with b | b <;> rcases n' with n' | n' <;>
      simp only [h1, h2, star_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, hCe, hCo,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false]
  have hcup : ∀ a b : Fin n, cupCoord (Matrix.of fun k ij => M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
      (fun k => e (eqv.symm k)) a b = cupCoeff M e (eqv.symm a) (eqv.symm b) := fun a b => by
    rw [cupCoord, Matrix.of_apply, SuperPoints.sum_fin_equiv eqv, cupCoeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.of_apply, Equiv.symm_apply_apply]
    ring
  have hCC : (cupCoord (Matrix.of fun k ij => M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
      (fun k => e (eqv.symm k)))ᴴ * cupCoord (Matrix.of fun k ij => M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k))
      (fun k => e (eqv.symm k)) = 1 := by
    ext n' b
    rw [Matrix.mul_apply, Matrix.one_apply, SuperPoints.sum_fin_equiv eqv]
    simp only [Matrix.conjTranspose_apply, hcup, Equiv.symm_apply_apply]
    rw [← if_congr eqv.symm.injective.eq_iff rfl rfl, ← hall]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hsm : s • (Matrix.of fun k ij => M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k) :
      Matrix (Fin n) (Fin n × Fin n) ℂ) = Matrix.of fun k ij => s * M (eqv.symm ij.1) (eqv.symm ij.2) (eqv.symm k) := by
    ext k ij
    simp
  exact unitNorm_of_cup_unitary _ _ hs (by rw [hsm]; exact hsp) (mul_eq_one_comm.mp hCC)

end SymPlGH.Evaluation.Symmetric
