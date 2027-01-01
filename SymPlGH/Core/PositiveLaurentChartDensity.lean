module

public import SymPlGH.Core.AffineHadamardComponentGenerators
public import SymPlGH.Core.AffinePolynomialInfiniteGrid
public import SymPlGH.Core.Finite.FiniteLaurentRowClearing
public import SymPlGH.Core.PositiveIntegerPolynomialAvoidance

/-!
# Positive rational points of a monomial chart

Pull an affine polynomial back to the unit parameters of the
chart. One Laurent shift clears all terms. Positive integer
parameters test the resulting polynomial, and their Laurent
products have positive rational entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open MvPolynomial
open scoped Classical BigOperators

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [CharZero K]

/-- A point obtained by evaluating the integer exponents of a chart. -/
def monomialChartTuple (exponent : I → J → ℤ) (z : J → Kˣ) : I → Kˣ :=
  fun i => ∏ j, z j ^ exponent i j

/-- Use a positive integer at each parameter. -/
def positiveIntegerUnits (n : J → ℕ) (j : J) : Kˣ :=
  Units.mk0 ((n j + 1 : ℕ) : K) (Nat.cast_ne_zero.mpr (by omega))

omit [Fintype I] [CharZero K] in
/-- The monomial chart tuple has the monomial values. -/
theorem monomialChartTuple_value (exponent : I → J → ℤ) (z : J → Kˣ) (i : I) :
    unitTupleValues (monomialChartTuple exponent z) i = ∏ j, (z j : K) ^ exponent i j := by
  change (Units.coeHom K) _ = _
  simp only [monomialChartTuple, map_prod, Units.coeHom_apply, Units.val_zpow_eq_zpow_val]

omit [CharZero K] in
private theorem chartMonomial_read (exponent : I → J → ℤ) (z : J → Kˣ)
    (m : I →₀ ℕ) :
    m.prod (fun i n => (unitTupleValues (monomialChartTuple exponent z) i) ^ n) =
      ∏ j, (z j : K) ^ (∑ i, (m i : ℤ) * exponent i j) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [monomialChartTuple_value]
  calc
    _ = ∏ i, ∏ j, (z j : K) ^ ((m i : ℤ) * exponent i j) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← zpow_natCast, ← Finset.prod_zpow]
      apply Finset.prod_congr rfl
      intro j _
      rw [← zpow_mul, mul_comm]
    _ = _ := by
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro j _
      have nonzero : (z j : K) ≠ 0 := (z j).ne_zero
      generalize (Finset.univ : Finset I) = s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s fresh ih =>
        rw [Finset.prod_insert fresh, Finset.sum_insert fresh, zpow_add₀ nonzero, ih]

omit [CharZero K] in
private theorem exists_polynomialZeroTest_monomialChart (exponent : I → J → ℤ)
    (p : MvPolynomial I K) :
    ∃ pullback : MvPolynomial J K, ∀ w : J → Kˣ,
      eval (unitTupleValues w) pullback = 0 ↔
        eval (unitTupleValues (monomialChartTuple exponent w)) p = 0 := by
  let width := Fintype.card p.support
  let index : Fin width ≃ p.support := (Fintype.equivFin _).symm
  let coeff (_ : Fin 1) (a : Fin width) := p.coeff (index a).val
  let powers (_ : Fin 1) (a : Fin width) (j : J) :=
    ∑ i, (((index a).val i : ℕ) : ℤ) * exponent i j
  let pullback : MvPolynomial J K := ∑ a, finiteLaurentClearedPolynomial coeff powers 0 a
  have evaluates (w : J → Kˣ) : eval (unitTupleValues w) pullback =
      finiteLaurentClearingScalar powers (unitTupleValues w) *
        eval (unitTupleValues (monomialChartTuple exponent w)) p := by
    simp only [pullback, map_sum, finiteLaurentClearedPolynomial_eval coeff powers
      (unitTupleValues w) (fun j => (w j).ne_zero), ← Finset.mul_sum]
    apply congrArg (finiteLaurentClearingScalar powers (unitTupleValues w) * ·)
    rw [MvPolynomial.eval_eq, ← p.support.sum_coe_sort]
    apply Fintype.sum_equiv index
    intro a
    change p.coeff (index a).val * (∏ j, (w j : K) ^
        (∑ i, (((index a).val i : ℕ) : ℤ) * exponent i j)) =
      p.coeff (index a).val * (index a).val.prod
        (fun i n => unitTupleValues (monomialChartTuple exponent w) i ^ n)
    rw [chartMonomial_read]
  refine ⟨pullback, fun w => ?_⟩
  rw [evaluates w, mul_eq_zero]
  exact or_iff_right (finiteLaurentClearingScalar_ne_zero powers
    (unitTupleValues w) (fun j => (w j).ne_zero))

/-- Positive integer parameters give a dense subset of the
affine values of any monomial chart. -/
theorem monomialChartTuple_mem_positiveIntegerClosure
    (exponent : I → J → ℤ) (z : J → Kˣ) :
    unitTupleValues (monomialChartTuple exponent z) ∈ polynomialClosure
      (Set.range fun n : J → ℕ => unitTupleValues (monomialChartTuple exponent (positiveIntegerUnits n))) := by
  intro p vanishes
  obtain ⟨pullback, reads⟩ := exists_polynomialZeroTest_monomialChart exponent p
  have zero : pullback = 0 := by
    by_contra nonzero
    obtain ⟨n, survives⟩ := exists_positiveIntegerTuple_avoiding_finite_polynomials
      (fun _ : Fin 1 => pullback) (fun _ => nonzero)
    apply survives 0
    let w : J → Kˣ := positiveIntegerUnits n
    change eval (unitTupleValues w) pullback = 0
    exact (reads w).mpr (vanishes _ ⟨n, rfl⟩)
  exact (reads z).mp (zero ▸ map_zero _)

omit [Fintype I] in
/-- At positive integer points the monomial chart values are positive rationals. -/
theorem monomialChartTuple_positiveRational (exponent : I → J → ℤ) (n : J → ℕ) (i : I) :
    ∃ r : ℚ, 0 < r ∧ (r : K) =
      unitTupleValues (monomialChartTuple exponent (positiveIntegerUnits n)) i := by
  let r j := ((n j + 1 : ℕ) : ℚ)
  refine ⟨∏ j, r j ^ exponent i j,
    Finset.prod_pos (fun j _ => zpow_pos (by dsimp [r]; positivity) _) , ?_⟩
  rw [monomialChartTuple_value]
  change algebraMap ℚ K _ = _
  rw [map_prod]
  simp only [map_zpow₀, r, map_natCast, positiveIntegerUnits, Units.val_mk0]

/-- Saturated unit equations give a dense set of positive rational
points in the original affine component. -/
theorem polynomialClosure_positiveRationals_of_saturatedRelations
    (Y : Set (I → K)) (closed : polynomialClosure Y = Y)
    (irreducible : @IsIrreducible _ (affinePolynomialTopology I K) Y) (ones : 1 ∈ Y)
    (S : Set (I → Kˣ))
    (forms : ∀ u : I → Kˣ, unitTupleValues u ∈ Y ↔
      ∀ e, e ∈ saturatedTorusLattice S → torusCharacter e u = 1) :
    polynomialClosure {x ∈ Y | ∀ i, ∃ r : ℚ, 0 < r ∧ (r : K) = x i} = Y := by
  let positive := {x ∈ Y | ∀ i, ∃ r : ℚ, 0 < r ∧ (r : K) = x i}
  refine Set.Subset.antisymm ?_ ?_
  · calc
      polynomialClosure positive ⊆ polynomialClosure Y := polynomialClosure_mono (fun _ h => by exact h.1)
      _ = Y := closed
  · obtain ⟨r, exponent, chart⟩ := exists_monomialChart_of_saturatedTorusRelations S
    have contains (u : I → Kˣ) (mem : unitTupleValues u ∈ Y) :
        unitTupleValues u ∈ polynomialClosure positive := by
      obtain ⟨z, read⟩ := (chart Kˣ u).mp ((forms u).mp mem)
      have equal : u = monomialChartTuple exponent z := funext read
      rw [equal]
      apply polynomialClosure_mono _ (monomialChartTuple_mem_positiveIntegerClosure exponent z)
      rintro _ ⟨n, rfl⟩
      let w := monomialChartTuple exponent (positiveIntegerUnits n : Fin r → Kˣ)
      exact ⟨(forms w).mpr ((chart Kˣ w).mpr ⟨_, fun _ => rfl⟩),
        monomialChartTuple_positiveRational exponent n⟩
    calc
      Y = polynomialClosure (unitTupleValues '' unitTuplesIn Y) :=
        (polynomialClosure_unitTuplesIn Y closed irreducible ones).symm
      _ ⊆ polynomialClosure (polynomialClosure positive) :=
        polynomialClosure_mono (by rintro _ ⟨u, mem, rfl⟩; exact contains u mem)
      _ = _ := polynomialClosure_idempotent positive

end SymPlGH
