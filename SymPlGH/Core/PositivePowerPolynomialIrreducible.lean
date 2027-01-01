module

public import SymPlGH.Core.AffinePolynomialTopology
public import SymPlGH.Core.Finite.FinitePositivePowerSumsRepeated
public import SymPlGH.Core.PositiveHadamardPowerClosureCompatibility
public import Mathlib.Topology.Irreducible

/-!
# Irreducible closure of positive spectral powers

A polynomial evaluated on powers of a finite positive tuple is a
finite exponential sum with positive bases. Infinitely many zeros
make it vanish at every exponent. The polynomial closure is
therefore irreducible and retains the exponent-zero tuple.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH.BridgeKernel
open scoped Classical BigOperators

variable {I K : Type} [Fintype I] [Field K]

private theorem eval_on_positive_power_eq_zero_of_infinite
    (a : I → K) (ρ : I → ℝ) (embed : K →+* ℂ)
    (read : ∀ i, embed (a i) = (ρ i : ℂ)) (positive : ∀ i, 0 < ρ i)
    (P : MvPolynomial I K)
    (zeros : {n : ℕ | MvPolynomial.eval (fun i => a i ^ n) P = 0}.Infinite) :
    ∀ n : ℕ, MvPolynomial.eval (fun i => a i ^ n) P = 0 := by
  let base (d : P.support) := ∏ i : I, ρ i ^ d.val i
  let coefficient (d : P.support) := embed (P.coeff d.val)
  have basePositive (d : P.support) : 0 < base d :=
    Finset.prod_pos (fun i _ => pow_pos (positive i) _)
  have value (n : ℕ) :
      embed (MvPolynomial.eval (fun i => a i ^ n) P) =
        ∑ d : P.support, (base d : ℂ)^n * coefficient d := by
    rw [MvPolynomial.eval_eq', map_sum, ← P.support.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro d _
    simp only [base, coefficient, map_mul, map_prod, map_pow, read, Complex.ofReal_prod,
      Complex.ofReal_pow]
    rw [mul_comm]
    congr 1
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have sumZeros :
      {n : ℕ | (∑ d : P.support, (base d : ℂ)^n * coefficient d) = 0}.Infinite :=
    zeros.mono fun n hn => (value n).symm.trans (by rw [hn, map_zero])
  intro n
  apply embed.injective
  rw [value, map_zero]
  exact finite_positive_power_sum_all_zero_of_infinite_zeros base coefficient basePositive sumZeros n

/-- For positive real spectral values, the polynomial closure of the positive Hadamard powers
    equals the closure of all powers. -/
theorem positiveHadamardPowerClosure_eq_powerClosure
    (a : I → K) (ρ : I → ℝ) (embed : K →+* ℂ)
    (read : ∀ i, embed (a i) = (ρ i : ℂ)) (positive : ∀ i, 0 < ρ i) :
    polynomialClosure (positiveHadamardPowers a) =
      polynomialClosure (Set.range (fun n : ℕ => fun i => a i ^ n)) := by
  apply Set.Subset.antisymm
  · apply polynomialClosure_mono
    rintro _ ⟨n, rfl⟩
    exact ⟨n+1, rfl⟩
  · intro x hx P vanishes
    apply hx P
    rintro _ ⟨n, rfl⟩
    have infinite : {j : ℕ | MvPolynomial.eval (fun i => a i ^ j) P = 0}.Infinite := by
      refine (Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono ?_
      rintro (_ | j) hj
      · exact False.elim (hj.2 rfl)
      · exact vanishes _ ⟨j,rfl⟩
    exact eval_on_positive_power_eq_zero_of_infinite a ρ embed read positive P infinite n

/-- The affine closure of the strictly positive powers of a
positive tuple is irreducible in the polynomial topology. -/
theorem positiveHadamardPowerClosure_isIrreducible
    (a : I → K) (ρ : I → ℝ) (embed : K →+* ℂ)
    (read : ∀ i, embed (a i) = (ρ i : ℂ)) (positive : ∀ i, 0 < ρ i) :
    @IsIrreducible (I → K) (affinePolynomialTopology I K)
      (polynomialClosure (positiveHadamardPowers a)) := by
  rw [positiveHadamardPowerClosure_eq_powerClosure a ρ embed read positive]
  let : TopologicalSpace (I → K) := affinePolynomialTopology I K
  let S := Set.range (fun n : ℕ => fun i => a i ^ n)
  let T := polynomialClosure S
  have points (n : ℕ) : (fun i => a i ^ n) ∈ T := subset_polynomialClosure S ⟨n, rfl⟩
  change IsIrreducible T
  refine ⟨⟨_, points 0⟩, ?_⟩
  apply isPreirreducible_iff_isClosed_union_isClosed.mpr
  intro A B closedA closedB cover
  by_contra absent
  obtain ⟨left, right⟩ := not_or.mp absent
  have separates (Z : Set (I → K)) (closed : IsClosed Z) (miss : ¬ T ⊆ Z) :
      ∃ x ∈ T, ∃ P ∈ vanishingPolynomials Z, MvPolynomial.eval x P ≠ 0 := by
    obtain ⟨x, hx, missing⟩ := Set.not_subset.mp miss
    rw [← (isClosed_affinePolynomialTopology_iff Z).mp closed] at missing
    change ¬ (∀ P ∈ vanishingPolynomials Z, MvPolynomial.eval x P = 0) at missing
    push Not at missing
    exact ⟨x, hx, missing⟩
  obtain ⟨x,hx,P,hP,liveP⟩ := separates A closedA left
  obtain ⟨y,hy,Q,hQ,liveQ⟩ := separates B closedB right
  let pZeros := {n : ℕ | MvPolynomial.eval (fun i => a i ^ n) P = 0}
  let qZeros := {n : ℕ | MvPolynomial.eval (fun i => a i ^ n) Q = 0}
  have zerosCover (n : ℕ) : n ∈ pZeros ∪ qZeros := by
    rcases cover (points n) with h | h
    · exact Or.inl (hP _ h)
    · exact Or.inr (hQ _ h)
  have vanish (R : MvPolynomial I K) (infinite : {n : ℕ |
      MvPolynomial.eval (fun i => a i ^ n) R = 0}.Infinite) : R ∈ vanishingPolynomials S := by
    rintro _ ⟨n, rfl⟩
    exact eval_on_positive_power_eq_zero_of_infinite a ρ embed read positive R infinite n
  by_cases many : pZeros.Infinite
  · exact liveP (hx P (vanish P many))
  · have manyQ : qZeros.Infinite := by
      intro finiteQ
      exact Set.infinite_univ (((Set.not_infinite.mp many).union finiteQ).subset (fun n _ => zerosCover n))
    exact liveQ (hy Q (vanish Q manyQ))

end SymPlGH
