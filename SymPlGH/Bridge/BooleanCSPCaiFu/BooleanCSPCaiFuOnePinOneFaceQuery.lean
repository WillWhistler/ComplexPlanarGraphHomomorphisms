module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOnePinRatioTwoOneFace

/-!
# Paid one-pin projective unary around the all-ones vacuum

This is the colour-dual of the checked zero-face Lemma 3.9 query.
An actual scaled left one pin and a bounded left copy fan read the
all-ones coefficient and a distinct supported coefficient. A
supplied actual right EQ₂ returns the unary to the constraint
shore; one source query removes its projective signature.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

/-- Symmetric paid Lemma 3.9 endpoint for a supported all-ones word.
The unary and its projective scalar are physical, and the query has
exactly one original-palette oracle instance. -/
theorem caiFuActualFree_oneFace_distinctValues_projectiveTerminal
    (P : Presentation 2)
    (onePin : PaletteFormalBoundary P.palette
      (fun _ : Fin 1 => true))
    (oneScalar : P.K) (honeScalar : oneScalar ≠ 0)
    (honePin : ∀ state : Fin 2,
      onePin.sourceValue ![state] =
        if state = 1 then oneScalar else 0)
    (arity : ℕ)
    (right : PaletteFormalBoundary P.palette
      (fun _ : Fin arity => false))
    (gate : ∀ width : ℕ, width ≤ arity →
      CaiFuCopyReadoutGateResource P.palette width)
    (rightEquality : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (hequality : ∀ x y : Fin 2,
      rightEquality.sourceValue ![x, y] =
        if x = y then 1 else 0)
    (hones : right.sourceValue (fun _ => 1) ≠ 0)
    (hpair : DistinctNonzeroValueSupport right.sourceValue) :
    CaiFuPhysicalProjectiveTerminal P := by
  obtain ⟨first, second, hfirst, hsecond, hdistinct⟩ := hpair
  have hchoice : ∃ point : Fin arity → Fin 2,
      right.sourceValue point ≠ 0 ∧
      right.sourceValue point ≠ right.sourceValue (fun _ => 1) := by
    by_cases hfirstOnes :
        right.sourceValue first = right.sourceValue (fun _ => 1)
    · refine ⟨second, hsecond, ?_⟩
      intro hsecondOnes
      exact hdistinct (hfirstOnes.trans hsecondOnes.symm)
    · exact ⟨first, hfirst, hfirstOnes⟩
  obtain ⟨point, hpoint, hdiff⟩ := hchoice
  have hnotOnes : point ≠ fun _ => 1 := by
    intro heq
    exact hdiff (by rw [heq])
  obtain ⟨leftUnary, scale, hscale, hreadZero, hreadOne⟩ :=
    caiFuActualFree_oneFace_copyReadout
      P.palette onePin oneScalar honeScalar honePin
      arity right point hnotOnes gate
  let a := right.sourceValue point * scale
  let w := right.sourceValue (fun _ => 1) /
    right.sourceValue point
  have ha : a ≠ 0 := mul_ne_zero hpoint hscale
  have hwzero : w ≠ 0 := div_ne_zero hones hpoint
  have hwone : w ≠ 1 := by
    intro equal
    exact hdiff ((div_eq_one_iff_eq hpoint).mp equal).symm
  let unary := turnOnePositivePort P.palette leftUnary rightEquality
  have htable (state : Fin 2) :
      unary.sourceValue ![state] =
        a * (if state = 0 then 1 else w) := by
    rw [caiFuLeftUnary_throughRightEquality_value
      P.palette leftUnary rightEquality hequality state]
    fin_cases state
    · simpa [a] using hreadZero
    · change leftUnary.sourceValue ![(1 : Fin 2)] = a * w
      rw [hreadOne]
      dsimp [a, w]
      field_simp [hpoint]
  let query := caiFuScaledRightUnaryStructuredFiniteQuery
    P unary a w ha htable
  refine ⟨unary, a, w, query, ha, hwzero, hwone,
    htable, ?_⟩
  intro input
  exact caiFuScaledRightUnaryStructuredFiniteQuery_oneQuery
    P unary a w ha htable input

end SymPlGH.Bridge
