module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualScaledZeroSection
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauRatioTwoQuery

/-!
# Original-palette ratio-two query from actual scaled pins

The two-point face already supports physical scaled pins. This
theorem carries that support through the projective unary and its
source-paid one-query elimination over the unchanged palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact

/-- Scaled pins with distinct values give the ratio-two query. -/
theorem caiFuActualScaledPins_distinctValues_ratioTwoQuery
    (P : Presentation 2)
    (zero_pin onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (zeroScalar oneScalar : P.K)
    (hzeroScalar : zeroScalar ≠ 0)
    (honeScalar : oneScalar ≠ 0)
    (hzero : ∀ state : Fin 2,
      zero_pin.sourceValue ![state] =
        if state = 0 then zeroScalar else 0)
    (hone : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (copyOne : CaiFuNamedLeftCopyOne P.palette)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette
      (fun _ : Fin arity => false))
    (hpair : DistinctNonzeroValueSupport right.sourceValue)
    (hratio : CaiFuRatioTwoNonzero right.sourceValue) :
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
      a ≠ 0 ∧ w ≠ 0 ∧ w ≠ 1 ∧ w ^ 4 ≠ 1 ∧
      (w = 2 ∨ 2 * w = 1) ∧
      (∀ state : Fin 2,
        unary.sourceValue ![state] =
          a * (if state = 0 then 1 else w)) ∧
      (∀ input : PlaneInput
          (P.extend [] [caiFuProjectiveUnarySignature w]),
        (query.queries input).length = 1) := by
  obtain ⟨first, second, hfirst, hsecond, hdiff, hminimal⟩ :=
    exists_minimal_distinctNonzeroValue_pair right.sourceValue hpair
  obtain ⟨residualArity, residual, residualFirst,
    residualSecond, _hbound, hresidualFirst,
    hresidualSecond, hresidualDiff, hfull,
    hsupport, hresidualRatio⟩ :=
      caiFuActualFree_minimalDistinctPair_twoPointFace_ratioTwo
        P.palette zero_pin onePin zeroScalar oneScalar
        hzeroScalar honeScalar hzero hone
        arity right first second hfirst hsecond hdiff
        hminimal hratio
  obtain ⟨unary, a, w, ha, hwZero, hwOne, hwFourth,
    hwRatio, htable⟩ :=
    letI : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
    caiFuActualTwoPoint_projectiveRightUnary_ratioTwo
      P.palette copyOne residualArity residual
      residualFirst residualSecond hfull hsupport
      hresidualFirst hresidualSecond hresidualDiff
      hresidualRatio
  let query := caiFuScaledRightUnaryStructuredFiniteQuery
    P unary a w ha htable
  refine ⟨unary, a, w, query, ha, hwZero, hwOne,
    hwFourth, hwRatio, htable, ?_⟩
  intro input
  exact caiFuScaledRightUnaryStructuredFiniteQuery_oneQuery
    P unary a w ha htable input

end SymPlGH.Bridge
