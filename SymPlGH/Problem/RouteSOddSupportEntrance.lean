module

public import SymPlGH.Problem.Spectator.SpectatorTagOneMasks

/-!
# The paid support pair at the odd entrance

The two original charged unaries, their neutral support masks and
their opposite-charge columns all belong to the same expanded palette.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open scoped Classical

namespace SelectedUnary

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  (U : SelectedUnary R side)

/-- All fixed reads of one original flat supported state. -/
structure FlatSupportResources : Prop where
  mask : Nonempty (PlacedUnaryField R side 0
    (fun x => if U.gadget.tensor (fun _ => x.val) = 0 then 0 else 1))
  opposite : Nonempty (PlacedUnaryField R side (-U.grade) (fun x => (U.normalized x)⁻¹))
  norm : ∀ x, ‖P.field.complexEmbedding (U.normalized x)‖ =
    if U.gadget.tensor (fun _ => x.val) = 0 then 0 else 1
  conjugate : ∀ x, P.field.complexEmbedding ((U.normalized x)⁻¹) =
    star (P.field.complexEmbedding (U.normalized x))

/-- Finitely many unary rays give the flat support resources. -/
theorem flatSupportResources_of_finiteRawType
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 1 => side)).Finite) :
    U.FlatSupportResources := by
  obtain ⟨opposite,norm,conjugate⟩ := U.exists_oppositeChargeConjugate finite
  exact ⟨U.exists_neutralSupportIndicator finite,opposite,norm,conjugate⟩

end SelectedUnary

namespace Spectator

open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.Bridge SymPlGH.Reduction.Exact

variable {q period : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  (C : FramedCyclicPresentation D period)

private abbrev ValueBits := valueBitEncoding C.field.toValueCodecPresentation

end Spectator
end SymPlGH.TwoSorted
