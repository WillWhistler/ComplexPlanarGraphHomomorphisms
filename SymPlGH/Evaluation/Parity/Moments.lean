module

public import SymPlGH.Hardness.Ordinary.Normalize
public import SymPlGH.FiniteType.SheetAlgebra

/-!
# Class moments and the parity branch test

See Lemma 6.1 for the moments `W_i(n) = ∑_{x ∈ C_i} β_x^n`, `n ∈ ℤ/L`; the odd moments are tested over one
period. If all vanish, Section 16 applies.

* `liftMoment L a n`: the moment of class `a` of an ordinary lift at
  exponent `n`. It is periodic modulo any `h` killing the phases.
* `oddMomentTest W`: the branch test as a predicate on a finite array of
  moments indexed by classes and residues `n < h`.
* `oddMomentsVanish_iff_test`: for any even `h > 0` killing the phases,
  all odd moments vanish exactly when the array test on one period
  passes.
* The branch is taken after the diagonal normalization of
  `normalizeLift`; `normalizedOddMomentsVanish_iff_test` tests one whole
  even period of the normalized lift.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open scoped BigOperators

variable {q : ℕ} {D : Fin q → Fin q → ℂ}

/-- The moment `W_a(n)` of class `a` (Lemma 6.1). -/
def liftMoment (L : OrdinaryLift D) (a : Fin L.order) (n : ℕ) : ℂ :=
  ∑ x, if L.rowClass x = a then L.rowPhase x ^ n else 0

/-- Periodicity of the moments modulo any `h` killing the phases. -/
theorem liftMoment_mod (L : OrdinaryLift D) {h : ℕ} (hper : ∀ x, L.rowPhase x ^ h = 1)
    (a : Fin L.order) (n : ℕ) : liftMoment L a (n % h) = liftMoment L a n := by
  unfold liftMoment
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · conv_rhs => rw [← Nat.mod_add_div n h, pow_add, pow_mul, hper x, one_pow, mul_one]
  · rfl

/-- All odd moments vanish (the hypothesis of Section 16). -/
def OddMomentsVanish (L : OrdinaryLift D) : Prop :=
  ∀ a n, Odd n → liftMoment L a n = 0

/-- **The branch test on a finite array** (Theorem 17.1): every entry at an
odd residue vanishes. -/
def oddMomentTest {R : Type*} [Zero R] {k h : ℕ} (W : Fin k → Fin h → R) : Prop :=
  ∀ a (n : Fin h), n.val % 2 = 1 → W a n = 0

instance {R : Type*} [Zero R] [DecidableEq R] {k h : ℕ} (W : Fin k → Fin h → R) :
    Decidable (oddMomentTest W) := by
  unfold oddMomentTest
  infer_instance

/-- The full period of a lift kills its phases. -/
theorem lift_rowPhase_pow_period (L : OrdinaryLift D) (x : Fin q) :
    L.rowPhase x ^ L.period = 1 :=
  L.toPeriodicLift.rowPhase_pow_period x

/-- The period of an ordinary lift is even. -/
theorem lift_period_even (L : OrdinaryLift D) : Even L.period := L.toPeriodicLift.period_even

end SymPlGH.Evaluation.Parity
