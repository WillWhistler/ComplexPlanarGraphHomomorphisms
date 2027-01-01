module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauRatioTwoQuery

/-!
# Factor-two escape through the physical Boolean tableau

Every recursive child that remains scaled Boolean has smaller arity.
The first trace that leaves that class has two different nonzero
values in the ratio two; its paid unary therefore has fourth power
different from one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor
  exists_tripleXor_witness_of_nonaffineSupport)

/-- The presentation has a physical unary gadget realizing the factor-two terminal case. -/
def CaiFuPhysicalRatioTwoTerminal (P : Presentation 2) : Prop :=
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
      (query.queries input).length = 1)

/-- The ordered one-section of a boundary is a scaled Boolean table. -/
theorem caiFuActualOrderedOneSection_scaledBoolean
    (P : Presentation 2) (k : ℕ)
    (source : PaletteFormalBoundary P.palette
      (fun _ : Fin (k + 2) => false))
    (onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (port : Fin (k + 2))
    (hscaled : CaiFuScaledBooleanTable source.sourceValue) :
    CaiFuScaledBooleanTable
      (caiFuActualOrderedOneSection k source onePin port).sourceValue := by
  obtain ⟨scalar, hscalar, hvalues⟩ := hscaled
  refine ⟨scalar * oneScalar, mul_ne_zero hscalar honeScalar, ?_⟩
  intro bits
  rw [caiFuActualOrderedOneSection_value
    k source onePin oneScalar honePin port bits]
  rcases hvalues (Fin.insertNth port 1 bits) with h | h
  · rw [h]
    exact Or.inl (zero_mul oneScalar)
  · rw [h]
    exact Or.inr rfl

end SymPlGH.Bridge
