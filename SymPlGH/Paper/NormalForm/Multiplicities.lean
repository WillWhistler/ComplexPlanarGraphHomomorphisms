module

public import SymPlGH.Paper.NormalForm.Value

/-!
# Admissible multiplicities exist

Over a field of characteristic zero every normal form has admissible
multiplicities. Number the distinct magnitudes `r_0, …, r_{p-1}` and take
`n_k = N^i` for the twins of magnitude `r_i`. Then `∑_k n_k θ_{(0,a,k)}^d` is the
value at `N` of the polynomial `∑_i π_{0,a}(d)_{r_i} X^i`, which is not zero when
the profile is not zero. The phases are roots of unity, so the profiles depend
on `d` only modulo a common period, and only finitely many polynomials occur;
any `N ≥ 1` that is a root of none of them will do.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open Polynomial
open scoped BigOperators

variable {K : Type} [Field K] {e m t : ℕ}

/-- Powers of an element of finite order depend on the exponent modulo any
exponent that kills it. -/
theorem pow_eq_pow_mod_of_pow_eq_one {x : K} {L : ℕ} (h : x ^ L = 1) (d : ℕ) :
    x ^ d = x ^ (d % L) := by
  conv_lhs => rw [← Nat.div_add_mod d L, pow_add, pow_mul, h, one_pow, one_mul]

/-- **Admissible multiplicities exist** for root-of-unity phases over a field
of characteristic zero. -/
theorem exists_admissibleMultiplicities [CharZero K]
    (θ : (Fin e → Fin 2) → Fin m → Fin t → K) (ρ : Fin t → K)
    (root : ∀ s a k, IsOfFinOrder (θ s a k)) : ∃ n, AdmissibleMultiplicities θ ρ n := by
  classical
  set S := Finset.univ.image ρ
  let idx : K → ℕ := fun r => if h : r ∈ S then (S.equivFin ⟨r, h⟩ : ℕ) else 0
  have idx_inj : ∀ r ∈ S, ∀ r' ∈ S, idx r = idx r' → r = r' := by
    intro r hr r' hr' h
    simp only [idx, dite_eq_left hr, dite_eq_left hr'] at h
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext h))
  let L : ℕ := ∏ p : (Fin e → Fin 2) × Fin m × Fin t, orderOf (θ p.1 p.2.1 p.2.2)
  have hL : 0 < L := Finset.prod_pos fun p _ => (root _ _ _).orderOf_pos
  have hθL : ∀ s a k, θ s a k ^ L = 1 := by
    intro s a k
    apply orderOf_dvd_iff_pow_eq_one.1
    exact Finset.dvd_prod_of_mem (fun p : (Fin e → Fin 2) × Fin m × Fin t =>
      orderOf (θ p.1 p.2.1 p.2.2)) (Finset.mem_univ (s, a, k))
  let poly : Fin m → ℕ → K[X] := fun a d => ∑ r ∈ S, C (phaseProfile θ ρ 0 a d r) * X ^ idx r
  have poly_ne : ∀ a d, phaseProfile θ ρ 0 a d ≠ 0 → poly a d ≠ 0 := by
    intro a d h hp
    apply h
    funext r
    by_cases hr : r ∈ S
    · have hc := congrArg (fun p => p.coeff (idx r)) hp
      simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single r (fun r' hr' hne => ite_eq_right fun h' =>
        hne (idx_inj _ hr' _ hr h'.symm))
        (fun h' => absurd hr h'), ite_eq_left rfl] at hc
      exact hc
    · unfold phaseProfile
      refine Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => hr ?_
      rw [← h']
      exact Finset.mem_image_of_mem ρ (Finset.mem_univ k)
  let bad : Finset K := (Finset.univ : Finset (Fin m × Fin L)).biUnion fun p =>
    (poly p.1 p.2).roots.toFinset
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset
    (insert 0 (bad.preimage (Nat.cast : ℕ → K) Nat.cast_injective.injOn))
  have hN0 : N ≠ 0 := fun h => hN (Finset.mem_insert.2 (Or.inl h))
  have hNbad : (N : K) ∉ bad := fun h => hN (Finset.mem_insert.2 (Or.inr (Finset.mem_preimage.2 h)))
  refine ⟨fun k => N ^ idx (ρ k), fun k => pow_pos (Nat.pos_of_ne_zero hN0) _,
    fun k l h => by simp only [h], ?_⟩
  intro a d h hsum
  have hmod : ∀ k, θ 0 a k ^ d = θ 0 a k ^ (d % L) := fun k =>
    pow_eq_pow_mod_of_pow_eq_one (hθL 0 a k) d
  have hprof : phaseProfile θ ρ 0 a d = phaseProfile θ ρ 0 a (d % L) := by
    funext r
    unfold phaseProfile
    exact Finset.sum_congr rfl fun k _ => by rw [hmod k]
  have hd : phaseProfile θ ρ 0 a (d % L) ≠ 0 := hprof ▸ h
  have key : ∑ k, (((N ^ idx (ρ k) : ℕ) : K)) * θ 0 a k ^ (d % L) =
      (poly a (d % L)).eval (N : K) := by
    have hw := sum_magnitudeWeight θ ρ (fun r => (N : K) ^ idx r) 0 a (d % L)
    push_cast
    rw [hw]
    simp only [poly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hzero : (poly a (d % L)).eval (N : K) = 0 := by
    rw [← key]
    refine Eq.trans ?_ hsum
    exact Finset.sum_congr rfl fun k _ => by rw [hmod k]
  apply hNbad
  refine Finset.mem_biUnion.2 ⟨(a, ⟨d % L, Nat.mod_lt _ hL⟩), Finset.mem_univ _, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (poly_ne _ _ hd)]
  exact hzero

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- A normal form over a field of characteristic zero has admissible
multiplicities. -/
theorem exists_admissible [CharZero K] : ∃ n, F.Admissible n :=
  exists_admissibleMultiplicities F.phase F.magnitude F.phase_root

end NormalForm

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- Admissible multiplicities on the rows exist. -/
theorem exists_rowAdmissible [CharZero K] : ∃ n, F.RowAdmissible n :=
  exists_admissibleMultiplicities F.rowPhase F.rowMagnitude F.rowPhase_root

/-- Admissible multiplicities on the columns exist. -/
theorem exists_colAdmissible [CharZero K] : ∃ n, F.ColAdmissible n :=
  exists_admissibleMultiplicities F.colPhase F.colMagnitude F.colPhase_root

end BipartiteNormalForm

end SymPlGH.Paper
