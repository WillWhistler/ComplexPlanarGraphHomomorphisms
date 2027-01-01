module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualFreePinDistinctFace
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDistinctValueQuery

/-!
# Distinct-value query with actual rather than named pins

The two colour pins may themselves be compound planar gadgets. The
query preserves their nonzero scales through the physical face and
uses only the final normalized unary in its oracle source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- One paid original-palette query from two distinct nonzero values,
with both pin colours realized by actual left boundaries. -/
theorem caiFuActualFreePinDistinctValues_originalQuery
    (P : Presentation 2)
    (zero_pin onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar oneScalar : P.K)
    (hzeroScalar : zeroScalar ≠ 0)
    (honeScalar : oneScalar ≠ 0)
    (hzeroPin : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette
      (fun _ : Fin arity => false))
    (hpair : DistinctNonzeroValueSupport right.sourceValue) :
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
  obtain ⟨first, second, hfirst, hsecond, hdiff,
    hminimal⟩ :=
      exists_minimal_distinctNonzeroValue_pair
        right.sourceValue hpair
  obtain ⟨residualArity, residual, residualFirst,
    residualSecond, _hbound, hresidualFirst,
    hresidualSecond, hresidualDiff, hfull,
    hsupport⟩ :=
      caiFuActualFree_minimalDistinctPair_twoPointFace
        P.palette zero_pin onePin zeroScalar oneScalar
        hzeroScalar honeScalar hzeroPin honePin arity right
        first second hfirst hsecond hdiff hminimal
  obtain ⟨unary, a, w, ha, hwZero, hwOne, htable⟩ :=
    caiFuActualTwoPoint_projectiveRightUnary
      P.palette copyOne residualArity residual
      residualFirst residualSecond hfull hsupport
      hresidualFirst hresidualSecond hresidualDiff
  let query := caiFuScaledRightUnaryStructuredFiniteQuery
    P unary a w ha htable
  refine ⟨unary, a, w, query, ha, hwZero, hwOne,
    htable, ?_⟩
  intro input
  exact caiFuScaledRightUnaryStructuredFiniteQuery_oneQuery
    P unary a w ha htable input

end SymPlGH.Bridge
