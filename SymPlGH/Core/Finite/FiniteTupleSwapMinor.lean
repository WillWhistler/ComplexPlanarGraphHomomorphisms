module

public import SymPlGH.Core.Finite.FiniteTupleKronecker
public import SymPlGH.Core.AffinePolynomialTopology

/-!
# Polynomial equations for product tables

The minors exchange one coordinate between two input tuples.
A live entry gives a common scale and one factor from each of
its coordinate slices. The zero table is also included.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Classical
variable {K I : Type*} [Field K] {n : ℕ}

/-- A tuple function is a Kronecker product exactly when all swap minors vanish. -/
theorem isKronecker_iff_swapMinors (u : (Fin n → I) → K) :
    IsKronecker u ↔ ∀ i x y,
      u x * u y = u (Function.update x i (y i)) * u (Function.update y i (x i)) := by
  constructor
  · rintro ⟨c, f, read⟩ i x y
    simp only [read, mul_mul_mul_comm c, ← Finset.prod_mul_distrib]
    apply congrArg ((c * c) * ·)
    apply Finset.prod_congr rfl
    intro j _
    by_cases same : j = i
    · subst j
      simp only [Function.update_self, mul_comm]
    · simp only [Function.update_of_ne same]
  · intro minors
    by_cases zero : u = 0
    · exact ⟨0, fun _ _ => 1, fun x => by simp [zero]⟩
    obtain ⟨base, active⟩ : ∃ x, u x ≠ 0 := by
      contrapose! zero
      exact funext zero
    let f (i : Fin n) (v : I) := u (Function.update base i v) / u base
    refine ⟨u base, f, fun x => ?_⟩
    let word (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then x i else base i
    have read (s : Finset (Fin n)) : u (word s) = u base * ∏ i ∈ s, f i (x i) := by
      induction s using Finset.induction_on with
      | empty =>
          have same : word ∅ = base := funext (fun i => by simp [word])
          rw [same, Finset.prod_empty, mul_one]
      | @insert i s fresh ih =>
          have atI : word (insert i s) i = x i := by simp [word]
          have replaced : Function.update (word (insert i s)) i (base i) = word s := by
            funext j
            by_cases same : j = i
            · subst j
              simp [word, fresh]
            · simp [word, same]
          have factor : u (word (insert i s)) = u (word s) * f i (x i) := by
            simp only [f, ← mul_div_assoc, eq_div_iff active]
            rw [minors i (word (insert i s)) base, replaced, atI]
          rw [factor, ih, Finset.prod_insert fresh, mul_right_comm, mul_assoc]
    have all : word Finset.univ = x := funext (fun i => by simp [word])
    exact all ▸ read Finset.univ

/-- Product tables form a closed locus for the polynomial topology. -/
theorem isClosed_kronecker :
    @IsClosed _ (affinePolynomialTopology (Fin n → I) K) {u | IsKronecker u} := by
  let tables : Set ((Fin n → I) → K) := {u | IsKronecker u}
  apply (isClosed_affinePolynomialTopology_iff tables).mpr
  refine Set.Subset.antisymm (fun u inClosure => ?_) (subset_polynomialClosure _)
  apply (isKronecker_iff_swapMinors u).mpr
  intro i x y
  let p : MvPolynomial (Fin n → I) K :=
    MvPolynomial.X x * MvPolynomial.X y -
      MvPolynomial.X (Function.update x i (y i)) * MvPolynomial.X (Function.update y i (x i))
  have on (v : (Fin n → I) → K) (mem : v ∈ tables) : MvPolynomial.eval v p = 0 := by
    simpa only [p, map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero] using
      (isKronecker_iff_swapMinors v).mp mem i x y
  have vanishes := (mem_polynomialClosure_iff tables u).mp inClosure p on
  simpa only [p, map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero] using vanishes

end SymPlGH
