module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualTriggeredSignCap

/-!
# Two actual equality boundaries for shore turns

The physical turn cycle needs unit binary equality on both shores. In
the unrestricted `EQᶜ` model the left cap is the named `EQᶜ₂` gate;
the remaining right cap is stated explicitly. No left `EQᶜ₄` is used.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Package two actual, unit-weight binary equalities for every
physical turn of an ordered mixed boundary. -/
noncomputable def caiFuActualEqualityCapsFromTwo
    (left : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (right : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (hleft : ∀ u v : Fin 2, left.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (hright : ∀ u v : Fin 2, right.sourceValue ![u,v] =
      if u = v then 1 else 0) :
    ActualEqualityCaps palette where
  cap
    | false => left
    | true => right
  value := by
    intro side
    cases side with
    | false =>
        funext bits
        have hbits : bits = ![bits 0, bits 1] := by
          funext i
          fin_cases i <;> rfl
        rw [hbits]
        exact hleft _ _
    | true =>
        funext bits
        have hbits : bits = ![bits 0, bits 1] := by
          funext i
          fin_cases i <;> rfl
        rw [hbits]
        exact hright _ _

/-- The named `EQᶜ₂` supplies the left equality boundary directly;
only the opposite-shore right equality remains a source resource. -/
noncomputable def CaiFuEvenParityGateResource.actualEqualityCaps
    (gate : CaiFuEvenParityGateResource palette 1)
    (right : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (hright : ∀ u v : Fin 2, right.sourceValue ![u,v] =
      if u = v then 1 else 0) :
    ActualEqualityCaps palette :=
  caiFuActualEqualityCapsFromTwo gate.boundary right
    (by
      intro u v
      have h := congrFun (gate.binary_cap_table palette) ![u,v]
      change gate.boundary.sourceValue ![u,v] =
        (if u = v then (1 : K) else 0) at h
      exact h)
    hright

end SymPlGH.Bridge
