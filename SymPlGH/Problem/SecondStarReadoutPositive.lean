module

public import SymPlGH.Problem.SecondStarReadout
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Definiteness of the second star readout

Summing the first controlled Grams gives the order times identity.
Therefore the squared Grams have trivial common kernel and give
a positive definite second readout.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators ComplexOrder ComplexConjugate Matrix Classical

variable {q : ℕ}

/-- The first powers of the controlled Grams sum to a scalar identity. -/
theorem firstStarReadout_eq_order_identity (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) :
    (∑ a, ∑ b, controlledDoubleStar H a b * (controlledDoubleStar H a b)ᴴ) = (q : ℂ) • 1 := by
  ext c e
  let factor (h a : Fin q) := conj (universalStar H a h c) * universalStar H a h e
  have each (a b : Fin q) :
      (controlledDoubleStar H a b * (controlledDoubleStar H a b)ᴴ) c e =
        ∑ h, factor h a * conj (factor h b) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, controlledDoubleStar, Complex.star_def,
      map_mul, starRingEnd_self_apply, factor]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
    ring
  have reordered :
      (∑ a : Fin q, ∑ b : Fin q, ∑ h : Fin q, factor h a * conj (factor h b)) =
        ∑ h : Fin q, ∑ a : Fin q, ∑ b : Fin q, factor h a * conj (factor h b) := by
    let C := Fin q × Fin q × Fin q
    let move : C ≃ C :=
      ⟨fun t => (t.2.2, t.1, t.2.1), fun t => (t.2.1, t.2.2, t.1), fun _ => rfl, fun _ => rfl⟩
    simpa only [C, Fintype.sum_prod_type] using
      Fintype.sum_equiv move (fun t => factor t.2.2 t.1 * conj (factor t.2.2 t.2.1))
        (fun t => factor t.1 t.2.1 * conj (factor t.1 t.2.2)) (fun _ => rfl)
  have pairing (h : Fin q) : (∑ a, factor h a) = (1 : Matrix (Fin q) (Fin q) ℂ) c e := by
    have left : (universalStarSlice H h)ᴴ * universalStarSlice H h = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin q))).mp (universalStarSlice_mul_conjTranspose H hadamard h)
    rw [← left, Matrix.mul_apply]
    rfl
  have sums (h : Fin q) :
      (∑ a, ∑ b, factor h a * conj (factor h b)) = (1 : Matrix (Fin q) (Fin q) ℂ) c e := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, pairing, Matrix.one_apply]
    split_ifs <;> simp
  simp only [Matrix.sum_apply, each, reordered, sums, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul]

private theorem sum_mulVec {I : Type*} [Fintype I]
    (A : I → Matrix (Fin q) (Fin q) ℂ) (v : Fin q → ℂ) :
    (∑ i, A i) *ᵥ v = ∑ i, A i *ᵥ v := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm

/-- The second readout is positive definite for every square
Hadamard block. -/
theorem secondStarReadout_posDef (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard) :
    (secondStarReadout H).PosDef := by
  let A (p : Fin q × Fin q) := controlledDoubleStar H p.1 p.2
  let Gram (p : Fin q × Fin q) := A p * (A p)ᴴ
  have herm (p : Fin q × Fin q) : (Gram p)ᴴ = Gram p :=
    (Matrix.posSemidef_self_mul_conjTranspose (A p)).isHermitian
  have square (p : Fin q × Fin q) : Gram p ^ 2 = (Gram p)ᴴ * Gram p := by
    rw [herm, pow_two]
  have psd (p : Fin q × Fin q) : (Gram p ^ 2).PosSemidef := by
    rw [square]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have second : secondStarReadout H = ∑ p, (Gram p) ^ 2 := by
    simp only [secondStarReadout, Fintype.sum_prod_type, Gram, A]
  rw [second]
  have semidefinite : (∑ p, (Gram p) ^ 2).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun p _ => psd p)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos semidefinite.isHermitian
  intro v vLive
  apply lt_of_le_of_ne' (semidefinite.dotProduct_mulVec_nonneg v)
  intro zero
  rw [sum_mulVec, dotProduct_sum] at zero
  have terms := (Finset.sum_eq_zero_iff_of_nonneg (fun p _ => (psd p).dotProduct_mulVec_nonneg v)).mp zero
  have vanish (p : Fin q × Fin q) : Gram p *ᵥ v = 0 := by
    apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero (Gram p) v).mp
    rw [← square]
    exact (psd p).dotProduct_mulVec_zero_iff.mp (terms p (Finset.mem_univ _))
  have all : (∑ p, Gram p) *ᵥ v = 0 := by rw [sum_mulVec]; simp only [vanish, Finset.sum_const_zero]
  have first : (∑ p, Gram p) = (q : ℂ) • 1 := by
    simpa only [Fintype.sum_prod_type, Gram, A] using firstStarReadout_eq_order_identity H hadamard
  rw [first, Matrix.smul_mulVec, Matrix.one_mulVec] at all
  obtain ⟨j, jLive⟩ : ∃ j, v j ≠ 0 := by
    by_contra! allZero
    exact vLive (funext allZero)
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.isLt.pos.ne'
  exact mul_ne_zero qLive jLive (congrFun all j)

/-- With one nonzero modulus, a positive definite second readout
must be diagonal. -/
theorem secondStarReadout_diagonal_of_equal_nonzero_moduli (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard)
    (uniform : ∀ c d a b, secondStarReadout H c d ≠ 0 → secondStarReadout H a b ≠ 0 →
      ‖secondStarReadout H c d‖ = ‖secondStarReadout H a b‖) :
    ∀ c d, c ≠ d → secondStarReadout H c d = 0 := by
  let Y := secondStarReadout H
  have positive := secondStarReadout_posDef H hadamard
  have normRead (a b : Fin q) : (‖Y a b‖ : ℂ) = Y a b := by
    rw [show Y a b = secondStarReadout H a b from rfl, secondStarReadout_eq_sum_norm_sq]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have equal (a b c d : Fin q) (live : Y a b ≠ 0) (other : Y c d ≠ 0) :
      Y a b = Y c d := by
    rw [← normRead a b, ← normRead c d, uniform a b c d live other]
  intro c d distinct
  change Y c d = 0
  by_contra live
  have sameDiag₁ := equal c c c d (positive.diag_pos (i := c)).ne' live
  have sameDiag₂ := equal d d c d (positive.diag_pos (i := d)).ne' live
  have sameOther : Y d c = Y c d := by
    have read := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M c d) positive.isHermitian
    change star (Y d c) = Y c d at read
    rwa [← normRead d c, Complex.star_def, Complex.conj_ofReal, normRead] at read
  let v : Fin q → ℂ := Pi.single c 1 - Pi.single d 1
  have vLive : v ≠ 0 := by
    intro zero
    have eq := congrFun zero c
    simp [v, distinct] at eq
  have energy : star v ⬝ᵥ (Y *ᵥ v) = 0 := by
    have vReal : star v = v := by
      funext i
      simp only [v, Pi.star_apply, Pi.sub_apply, ← starRingEnd_apply]
      simp [Pi.single_apply]
    rw [vReal]
    simp only [v, Matrix.mulVec_sub, sub_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply,
      single_one_dotProduct, Pi.sub_apply, sameDiag₁, sameDiag₂, sameOther, sub_self]
  exact (positive.dotProduct_mulVec_pos vLive).ne' energy

end SymPlGH.TwoSorted
