module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualZeroVacuumOnePin
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinDistinctQuery

/-!
# Lemma 3.9 zero-vacuum arm with one initial pin colour

When the right table has zero vacuum, an actual left zero pin
creates the missing left one pin by minimum support and EQ₁/EQ₂.
The two-colour distinct-value construction then yields a genuine
right unary and a paid original-palette query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- From only one actual scaled zero pin, a zero-vacuum right table
with two distinct nonzero values yields a nontrivial projective
right unary and an exact one-query reduction to the original
palette. -/
theorem caiFuActualSingleZeroPin_distinctValues_originalQuery
    (P : Presentation 2)
    (zero_pin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar : P.K) (hzeroScalar : zeroScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (copyTwo : CaiFuNamedLeftCopyTwo P.palette)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette
      (fun _ : Fin arity => false))
    (hpair : DistinctNonzeroValueSupport right.sourceValue)
    (vacuumZero : right.sourceValue (fun _ => 0) = 0) :
    ∃ (unary : PaletteFormalBoundary P.palette
        (fun _ : Fin 1 => false)) (a w : P.K)
      (query : StructuredFiniteQuery
        (planeInputBitEncoding
          (P.extend [] [caiFuProjectiveUnarySignature w]))
        (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P)
        (planarHolantTarget
          (P.extend [] [caiFuProjectiveUnarySignature w]))
        (planarHolantTarget P)),
      a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧
      (∀ state : Fin 2,
        unary.sourceValue ![state] =
          a * (if state = 0 then 1 else w)) ∧
      (∀ input : PlaneInput
          (P.extend [] [caiFuProjectiveUnarySignature w]),
        (query.queries input).length = 1) := by
  have hpair' := hpair
  obtain ⟨first, _second, hfirst, _hsecond,
    _hdiff⟩ := hpair
  obtain ⟨onePin, oneScalar, honeScalar, honePin⟩ :=
    caiFuActualFree_zeroVacuum_leftOnePin
      P.palette zero_pin zeroScalar hzeroScalar hzeroPin
      copyOne copyTwo arity right ⟨first, hfirst⟩ vacuumZero
  exact caiFuActualFreePinDistinctValues_originalQuery
    P zero_pin onePin zeroScalar oneScalar
    hzeroScalar honeScalar hzeroPin honePin
    copyOne arity right hpair'

end SymPlGH.Bridge
