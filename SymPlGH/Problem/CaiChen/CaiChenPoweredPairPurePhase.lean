module

public import SymPlGH.Problem.CaiChen.CaiChenPoweredPairQueryProgram
public import Mathlib.Algebra.BigOperators.Fin
public import SymPlGH.Core.Finite.FiniteRationalPhaseNormalization

/-!
# Pure phases in powered-pair matrices

A finite table of pure complex values has a common positive phase
order. On a powered-pair diagonal with exponent `r * order - 1`, every
phase cancels, leaving a sum of nonnegative integer powers.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped BigOperators

/-- A finite complex table whose phases have one common positive
order. Zero entries are represented by zero magnitude. -/
structure PureTableOrder {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → ℂ) where
  order : ℕ
  order_pos : 0 < order
  magnitude : (Fin (n + 1) → Fin d) → ℕ
  phase : (Fin (n + 1) → Fin d) → ℂ
  phase_pow : ∀ assignment, phase assignment ^ order = 1
  value_eq : ∀ assignment,
    f assignment = (magnitude assignment : ℂ) * phase assignment

end SymPlGH.Problem.CaiChen
