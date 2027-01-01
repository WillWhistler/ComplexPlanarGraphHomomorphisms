module

public import SymPlGH.Core.Boolean.BooleanModFourPhaseCharacter
public import SymPlGH.Core.Boolean.BooleanModFourDiagonalPivot
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
/-!
# Exact finite sums after an orthogonal mod-four pivot

The character of a mod-four quadratic phase factors over an
orthogonal pivot and remainder. These finite identities give the
one-variable and two-variable factors used by a recursive exact
Gauss-sum evaluator. They make no algorithmic running-time assertion.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {K : Type*} [CommRing K]
variable {V : Type*} [AddCommGroup V]
variable [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}

/-- Exact diagonal-pivot factorization over any finite collection of
vectors orthogonal to the selected pivot. -/
theorem BooleanModFourQuadratic.diagonal_sum
    {W : Type*} [Fintype W]
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (u : V) (w : W → V)
    (horth : ∀ t, C u (w t) = 0) :
    (∑ a : Bool, ∑ t : W,
      fourthPhase ι
        (Q (boolToF2 a • u + w t))) =
      (1 + fourthPhase ι (Q u)) *
        (∑ t : W, fourthPhase ι (Q (w t))) := by
  have hpoint (a : Bool) (t : W) :
      fourthPhase ι
        (Q (boolToF2 a • u + w t)) =
      (if a then fourthPhase ι (Q u) else 1) *
        fourthPhase ι (Q (w t)) := by
    rw [Q.character_polar ι hι,
      Q.map_smul,
      fourthPhase_z4OfF2_mul]
    simp [horth t, booleanSign]
    cases a <;> simp [boolToF2]
  simp_rw [hpoint]
  calc
    (∑ a : Bool, ∑ t : W,
        (if a then fourthPhase ι (Q u) else 1) *
          fourthPhase ι (Q (w t))) =
        (∑ a : Bool,
          if a then fourthPhase ι (Q u) else 1) *
            (∑ t : W, fourthPhase ι (Q (w t))) :=
      (Fintype.sum_mul_sum
        (fun a : Bool =>
          if a then fourthPhase ι (Q u) else 1)
        (fun t : W => fourthPhase ι (Q (w t)))).symm
    _ = _ := by
      simp [add_mul, add_comm]

/-- Exact hyperbolic-pair factorization over any finite collection of
vectors orthogonal to both pivot vectors. The full mod-four phase is
used, so all cancellation cases of the pair block are preserved. -/
theorem BooleanModFourQuadratic.alternating_pair_sum
    {W : Type*} [Fintype W]
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (u v : V) (huv : C u v = 1)
    (w : W → V)
    (horthU : ∀ t, C u (w t) = 0)
    (horthV : ∀ t, C v (w t) = 0) :
    (∑ a : Bool, ∑ b : Bool, ∑ t : W,
      fourthPhase ι
        (Q (boolToF2 a • u +
          boolToF2 b • v + w t))) =
      booleanHyperbolicBlock ι
        (phaseFin4 (Q u)) (phaseFin4 (Q v)) *
          (∑ t : W, fourthPhase ι (Q (w t))) := by
  have hpoint (a b : Bool) (t : W) :
      fourthPhase ι
        (Q (boolToF2 a • u +
          boolToF2 b • v + w t)) =
      ((if a then fourthPhase ι (Q u) else 1) *
        (if b then fourthPhase ι (Q v) else 1) *
          (if a && b then -1 else 1)) *
            fourthPhase ι (Q (w t)) := by
    rw [Q.pair_formula u v (w t)
      (boolToF2 a) (boolToF2 b)]
    rw [huv, horthU t, horthV t]
    simp only [mul_one, mul_zero, add_zero,
      fourthPhase_add ι hι,
      fourthPhase_evenLift ι hι,
      fourthPhase_z4OfF2_mul]
    cases a <;> cases b <;>
      simp [boolToF2, booleanSign]
  simp_rw [hpoint]
  have htag (z : ZMod 4) :
      fourthPhase ι (phaseFin4 z) =
        fourthPhase ι z := rfl
  calc
    (∑ a : Bool, ∑ b : Bool, ∑ t : W,
        ((if a then fourthPhase ι (Q u) else 1) *
          (if b then fourthPhase ι (Q v) else 1) *
            (if a && b then -1 else 1)) *
              fourthPhase ι (Q (w t))) =
        (∑ a : Bool, ∑ b : Bool,
          (if a then fourthPhase ι (Q u) else 1) *
            (if b then fourthPhase ι (Q v) else 1) *
              (if a && b then -1 else 1)) *
          (∑ t : W, fourthPhase ι (Q (w t))) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_mul]
      simp_rw [Finset.sum_mul]
    _ = _ := by
      simp only [booleanHyperbolicBlock,
        booleanLinearPhase, htag]

end SymPlGH.Core
