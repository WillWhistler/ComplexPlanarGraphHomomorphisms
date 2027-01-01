module

public import SymPlGH.Problem.CoherentMonomialSamples
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Coherent integer functionals that separate amplitude fibres

An integer functional separates a finite list of exponent vectors
by avoiding finitely many roots of code polynomials. Adding it to
a large multiple of a coherent functional preserves positivity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {J I : Type} [Fintype J] [Fintype I]

private theorem exists_separatingLaurentFunctional
    (amplitude : I → J → Multiplicative ℤ) :
    ∃ ℓ : J → ℤ, ∀ i j, laurentAlongWeight ℓ (amplitude i) =
      laurentAlongWeight ℓ (amplitude j) ↔ amplitude i = amplitude j := by
  let index := Fintype.equivFin J
  let code (v : J → Multiplicative ℤ) : Polynomial ℤ :=
    ∑ j : J, Polynomial.monomial (index j : ℕ) (v j).toAdd
  have coeff (v : J → Multiplicative ℤ) (j : J) :
      (code v).coeff (index j : ℕ) = (v j).toAdd := by
    unfold code
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro k _ h
      have values : (index j : ℕ) ≠ (index k : ℕ) := fun eq =>
        h (index.injective (Fin.ext eq.symm))
      rw [Polynomial.coeff_monomial, Finsupp.single_apply]
      simp [values, Ne.symm values]
    · simp
  have injective : Function.Injective code := by
    intro x y eq
    funext j
    apply Multiplicative.toAdd.injective
    have h := congrArg (fun f : Polynomial ℤ => f.coeff (index j : ℕ)) eq
    simpa only [coeff] using h
  have eval (v : J → Multiplicative ℤ) (t : ℤ) :
      (code v).eval t = laurentAlongWeight (fun j => t ^ (index j : ℕ)) v := by
    simp only [code, laurentAlongWeight, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro j _
    ac_rfl
  let bad (p : I × I) : Set ℤ :=
    if amplitude p.1 = amplitude p.2 then ∅ else
      {t | (code (amplitude p.1) - code (amplitude p.2)).IsRoot t}
  have finite (p : I × I) : (bad p).Finite := by
    by_cases h : amplitude p.1 = amplitude p.2
    · simp [bad, h]
    · unfold bad
      rw [ite_eq_right h]
      exact Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr (fun eq => h (injective eq)))
  obtain ⟨t, _, outside⟩ := (Set.infinite_univ.sdiff (Set.finite_iUnion finite)).nonempty
  refine ⟨fun j => t ^ (index j : ℕ), fun i j => ?_⟩
  constructor
  · intro eq
    by_contra h
    apply outside
    refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
    unfold bad
    rw [ite_eq_right h]
    change (code (amplitude i) - code (amplitude j)).eval t = 0
    rw [Polynomial.eval_sub, eval, eval, eq, sub_self]
  · intro h
    rw [h]

/-- Preserve strict positivity on the coordinate exponents while
separating every pair of distinct supplied amplitudes. -/
theorem exists_coherentSeparatingLaurentFunctional {d : ℕ}
    (β : Fin d → J → Multiplicative ℤ) (amplitude : I → J → Multiplicative ℤ)
    (ℓ : J → ℤ) (positive : ∀ i, 0 < laurentAlongWeight ℓ (β i)) :
    ∃ ℓ' : J → ℤ, (∀ i, 0 < laurentAlongWeight ℓ' (β i)) ∧
      ∀ i j, laurentAlongWeight ℓ' (amplitude i) = laurentAlongWeight ℓ' (amplitude j) ↔
        amplitude i = amplitude j := by
  obtain ⟨probe, separates⟩ := exists_separatingLaurentFunctional amplitude
  let first (i : Fin d) := |laurentAlongWeight probe (β i)|
  let second (p : I × I) := |laurentAlongWeight probe (amplitude p.1) -
    laurentAlongWeight probe (amplitude p.2)|
  let N : ℤ := 1 + (∑ i : Fin d, first i) + ∑ p : I × I, second p
  have fstNonneg : 0 ≤ ∑ i : Fin d, first i := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have sndNonneg : 0 ≤ ∑ p : I × I, second p := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have Npos : 0 < N := by dsimp only [N]; omega
  have firstBound (i : Fin d) : first i < N := by
    have h := Finset.single_le_sum (fun j _ => abs_nonneg (laurentAlongWeight probe (β j)))
      (Finset.mem_univ i)
    change first i ≤ ∑ j : Fin d, first j at h
    dsimp only [N]
    omega
  have secondBound (p : I × I) : second p < N := by
    have h := Finset.single_le_sum
      (fun q : I × I => fun _ => abs_nonneg (laurentAlongWeight probe (amplitude q.1) -
        laurentAlongWeight probe (amplitude q.2))) (Finset.mem_univ p)
    change second p ≤ ∑ q : I × I, second q at h
    dsimp only [N]
    omega
  let ℓ' (j : J) := N * ℓ j + probe j
  have read (v : J → Multiplicative ℤ) :
      laurentAlongWeight ℓ' v = N * laurentAlongWeight ℓ v + laurentAlongWeight probe v := by
    unfold laurentAlongWeight ℓ'
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨ℓ', fun i => ?_, fun i j => ?_⟩
  · rw [read]
    have h := firstBound i
    have hconst : N ≤ N * laurentAlongWeight ℓ (β i) := by
      simpa only [zero_add, mul_one] using mul_le_mul_of_nonneg_left
        (Int.add_one_le_iff.mpr (positive i)) Npos.le
    have absLower : -first i ≤ laurentAlongWeight probe (β i) := neg_abs_le _
    omega
  · constructor
    · intro heq
      rw [read, read] at heq
      let x := laurentAlongWeight ℓ (amplitude i) - laurentAlongWeight ℓ (amplitude j)
      let y := laurentAlongWeight probe (amplitude i) - laurentAlongWeight probe (amplitude j)
      have signed : y = -(N * x) := by
        dsimp only [y, x]
        rw [mul_sub]
        linarith
      have xzero : x = 0 := by
        by_contra h
        have lower : N ≤ N * |x| := by
          simpa only [zero_add, mul_one] using
            mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr (abs_pos.mpr h)) Npos.le
        have eq : second (i, j) = N * |x| := by
          change |y| = _
          rw [signed, abs_neg, abs_mul, abs_of_pos Npos]
        exact (secondBound (i, j)).not_ge (by rw [eq]; exact lower)
      have hy : y = 0 := by rw [signed, xzero, mul_zero, neg_zero]
      exact (separates i j).mp (sub_eq_zero.mp hy)
    · intro h
      rw [h]

end SymPlGH.TwoSorted
