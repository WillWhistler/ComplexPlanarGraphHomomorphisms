module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedParityFirstRightUnary
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryMenu

/-!
# A direct right-shore form of Cai–Fu Lemma 3.1

Both physical branches retain a right unary. In the first branch,
a scaled right one pin is turned through the already named left
`EQᶜ₂` gate, supplying exactly the positive one pin required by the
closest antipodal face in the second branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {F : Type} [Field F] {palette : Palette F 2}

/-- A mixed right signature gives an actual mixed right unary. -/
theorem CaiFuEQcResourcesUpTo.actualMixedRightUnary_of_mixedRight
    {arity : ℕ}
    (resources : CaiFuEQcResourcesUpTo palette arity)
    (right : PaletteFormalBoundary palette
      (fun _ : Fin arity => false))
    (hmixed : MixedParitySupport right.sourceValue) :
    ∃ unary : PaletteFormalBoundary palette
        (fun _ : Fin 1 => false),
      CaiFuProjectiveMixedUnaryTable unary.sourceValue := by
  obtain ⟨first, second, hfirst, hsecond, hodd⟩ := hmixed
  have hmixed' : MixedParitySupport right.sourceValue :=
    ⟨first, second, hfirst, hsecond, hodd⟩
  have harity : 1 ≤ arity := by
    cases arity with
    | zero => simp [booleanHammingDistance] at hodd
    | succ _ => omega
  let gate := resources.evenParity 1 harity
  obtain ⟨unary, hpin | hprojective⟩ :=
    resources.actualFirstBranch_rightUnary right hmixed'
  · obtain ⟨scalar, hscalar, htable⟩ := hpin
    let onePin := turnOneNegativePort palette unary gate.boundary
    have hgate (bits : Fin 2 → Fin 2) :
        gate.boundary.sourceValue bits =
          if bits 0 = bits 1 then (1 : F) else 0 := by
      exact congrFun (gate.binary_cap_table palette) bits
    have hleftTable (state : Fin 2) :
        onePin.sourceValue ![state] =
          if state = 1 then scalar else 0 := by
      have hturn := caiFuRightUnary_throughEquality
        palette unary gate.boundary hgate
      have hvalue := congrFun hturn ![state]
      change onePin.sourceValue ![state] =
        unary.sourceValue ![state] at hvalue
      rw [hvalue]
      exact htable state
    exact resources.actualSecondBranch_rightUnary
      right hmixed' onePin scalar hscalar hleftTable
  · exact ⟨unary, hprojective⟩

end SymPlGH.Bridge
