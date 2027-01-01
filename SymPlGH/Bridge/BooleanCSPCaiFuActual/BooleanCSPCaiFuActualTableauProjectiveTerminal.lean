module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTableauSupportSplit
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDistinctValueQuery

/-!
# Smaller nonaffine child or an original-palette projective query

The physical Boolean tableau split has a strict arity drop in each
recursive case. When its all-one trace has two different nonzero
values, the checked two-colour face construction ends in a paid
one-query projective unary over the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsBinaryAffineSupport binaryXor)

/-- The exact Cai–Fu §3.9 output required by the higher-arity tableau.
It includes the physical unary, its nonzero projective normalization,
and a costed one-query elimination into the original palette. -/
def CaiFuPhysicalProjectiveTerminal (P : Presentation 2) : Prop :=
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
      (query.queries input).length = 1)

end SymPlGH.Bridge
