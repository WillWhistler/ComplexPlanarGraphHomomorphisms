module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualOneVacuumZeroPin
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinDistinctQuery

/-!
# Lemma 3.9 all-ones-vacuum arm with one initial pin colour

An actual left one pin, together with a right source whose
all-ones value vanishes, constructs the missing left zero pin.
The physical two-colour face then gives a genuine right unary
and an exact original-palette query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- A single actual scaled left one pin suffices when the right
table has two distinct nonzero values and zero all-ones entry. -/
theorem caiFuActualSingleOnePin_distinctValues_originalQuery
    (P : Presentation 2)
    (onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (copyTwo : CaiFuNamedLeftCopyTwo P.palette)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette
      (fun _ : Fin arity => false))
    (hpair : DistinctNonzeroValueSupport right.sourceValue)
    (vacuumZero : right.sourceValue (fun _ => 1) = 0) :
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
  obtain ⟨first, _second, hfirst, _hsecond, _hdiff⟩ := hpair
  obtain ⟨zero_pin, zeroScalar, hzeroScalar, hzeroPin⟩ :=
    caiFuActualFree_oneVacuum_leftZeroPin
      P.palette onePin oneScalar honeScalar honePin
      copyOne copyTwo arity right ⟨first, hfirst⟩ vacuumZero
  exact caiFuActualFreePinDistinctValues_originalQuery
    P zero_pin onePin zeroScalar oneScalar
    hzeroScalar honeScalar hzeroPin honePin
    copyOne arity right hpair'

end SymPlGH.Bridge
