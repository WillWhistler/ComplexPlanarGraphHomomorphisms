module

public import SymPlGH.Problem.BlackFace.BlackFaceNativeWireTrace
public import SymPlGH.Problem.NativeSeam.NativeSeamSocketTypes
public import SymPlGH.Problem.Entrance.EntrancePaidTemplateGeometry
/-!
# The literal repeated-cap template for the mixed entrance
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted NativeRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The paid repeated graph with its actual physical port numbering
and the global addresses in that contour order. -/
def mixedTraceLiteralTemplate (cap : ResidueBoundaryGadget R (fun _ : Fin 2 => false))
    (n : ℕ) (address : Fin (n*2) → TemplateSocket) : TemplateOccurrence P :=
  (cap.input.repeatDiagram n,
    List.ofFn (localSocketNumber ∘ (nativeFaceWireBoundary cap n).ports),
    List.range (n*2),List.ofFn address)

end SymPlGH.Record
