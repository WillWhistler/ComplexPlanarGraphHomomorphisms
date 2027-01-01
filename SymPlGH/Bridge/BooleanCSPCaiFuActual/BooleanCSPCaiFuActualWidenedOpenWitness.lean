module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualCopyBoundTransport
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryOpenCSP

/-!
# A fixed open-CSP witness across input-dependent copy bounds

Widening an actual direct-copy gadget leaves its CSP constraint,
internal-variable and ordered scope-owner data identical. Choosing
the small-bound relabelling once gives a single witness independent
of every source-dependent host bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- Widening the copy bound of a boundary preserves its open CSP witness. -/
theorem PaletteFormalBoundary.widenCaiFuCopyBound_toOpenCSPWitness
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    {n small large : ℕ} (hle : small ≤ large)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette right small)
      (fun _ : Fin n => false)) :
    (actual.widenCaiFuCopyBound hle).toOpenCSPWitness =
      (actual.widenCaiFuCopyBound
        (Nat.le_refl small)).toOpenCSPWitness := by
  unfold PaletteFormalBoundary.widenCaiFuCopyBound
  unfold PaletteFormalBoundary.toCaiFuBoundedCopy
  unfold PaletteFormalBoundary.relabelPalette
  unfold PaletteFormalBoundary.toOpenCSPWitness
  congr 1
  · funext right port
    unfold PaletteFormalBoundary.rightPortOwner
    congr 1
    unfold PaletteFormalBoundary.RightPortOwnerValid
    funext owner
    rcases owner with boundary | (left | circle)
    · congr 2
    · congr 2
    · rfl

end SymPlGH.Bridge
