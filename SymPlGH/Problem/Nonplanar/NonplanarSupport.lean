module

public import SymPlGH.Problem.NumberFieldRoots

/-!
# Support powers from a finite nonplanar frame

The finite frame at external arity `d*d` forces every ratio of two nonzero
entries of a realizable function to be a root of unity. Raising the function
pointwise to the presentation's fixed root exponent therefore produces a
constant on its support. The function power is itself realizable by parallel
placement; the normalized support indicator need only be realizable up to
the displayed nonzero scalar.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped NumberField
open scoped Classical

/-- Parallel placement realizes every pointwise Hadamard power. -/
theorem NonplanarRealizable.pointwisePow
    {F : Type*} [Field F] {d arity : ℕ}
    (L : WeightedLanguage F d)
    {f : (Fin arity → Fin d) → F}
    (hf : NonplanarRealizable L arity f) (M : ℕ) :
    NonplanarRealizable L arity (fun x => f x ^ M) := by
  induction M with
  | zero =>
      simpa using NonplanarRealizable.one (L := L) arity
  | succ M ih =>
      have hmul := NonplanarRealizable.mul ih hf
      simpa only [pow_succ] using hmul

/-- Under the square-arity finite-frame hypothesis, a fixed power of each
realizable function is a scalar multiple of its support indicator. The
scalar is the pivot entry raised to the same exponent. -/
theorem NonplanarRealizable.power_eq_scalar_support
    {d arity : ℕ} (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    {f : (Fin arity → Fin d) → P.K}
    (hf : NonplanarRealizable L arity f)
    (pivot : Fin arity → Fin d) (hpivot : f pivot ≠ 0) :
    NonplanarRealizable L arity
      (fun x => f x ^ rootExponentOfPresentation P) ∧
    (f pivot) ^ rootExponentOfPresentation P ≠ 0 ∧
    ∀ x, f x ^ rootExponentOfPresentation P =
      if f x = 0 then 0 else
        (f pivot) ^ rootExponentOfPresentation P := by
  classical
  let M := rootExponentOfPresentation P
  refine ⟨hf.pointwisePow L M, pow_ne_zero M hpivot, ?_⟩
  intro x
  by_cases hx : f x = 0
  · simp [hx, (rootExponentOfPresentation_pos P).ne']
  · have hratio :
        ∃ k : ℕ, 0 < k ∧ (f x / f pivot) ^ k = 1 :=
      NonplanarRealizable.nonzero_entry_ratio_has_finite_order_of_square
        L hfinite hf hx hpivot
    have hroot : (f x / f pivot) ^ M = 1 :=
      root_pow_rootExponentOfPresentation P _ hratio
    have hpow : f x ^ M = f pivot ^ M := by
      rw [div_pow] at hroot
      exact (div_eq_one_iff_eq (pow_ne_zero M hpivot)).mp hroot
    simp only [ite_eq_right hx]
    exact hpow

end SymPlGH.Problem
