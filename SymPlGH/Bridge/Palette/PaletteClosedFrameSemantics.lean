module

public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame
public import SymPlGH.Bridge.Palette.PaletteOperatorFamily
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryEvaluation

/-!
# Closed actual frames and official planar inputs

Every certified zero-boundary palette gadget recovers to an official
planar input, with exactly its free-circle scalar as the correction.
Conversely every official planar input is an actual zero-boundary gadget
with no free circles. These statements compare the concrete semantic
sets, rather than just their spans or visible quotients.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

/-- The value of an actual closed gadget is its recovered official Holant
value, multiplied by its explicit free-circle factor. -/
theorem PaletteFlagGadget.closed_evaluate_eq_recoveredPlaneInput
    {d : ℕ} (P : Presentation d)
    (gadget : OrderedGadget P.K d 0)
    (cert : PaletteFlagGadget P.palette gadget)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    let code := cert.labelledCode
    let hcode := cert.palette_plane_code hplanar
    let hclosed : code.shape.boundaryCount = 0 := gadget.boundaryCount_eq
    gadget.evaluate Fin.elim0 =
      (d : P.K) ^ gadget.shape.circles *
        holant P.palette
          (hcode.recoveredPlaneInput P code hclosed).val := by
  dsimp only
  let code := cert.labelledCode
  let hcode := cert.palette_plane_code hplanar
  let hclosed : code.shape.boundaryCount = 0 := gadget.boundaryCount_eq
  have hsig : gadget.signature = fun vertex =>
      closedPaletteSignature P.palette
        (gadget.shape.arity vertex) (cert.labels vertex) := by
    funext vertex
    exact cert.decoded vertex
  have hvalue : gadget.evaluate Fin.elim0 =
      (code.denote hcode.wellFormed
        (closedPaletteSignature P.palette)).evaluate
          (fun boundary => Fin.elim0 (Fin.cast hclosed boundary)) := by
    simp only [OrderedGadget.evaluate, LabelledCode.denote]
    rw [hsig]
    congr 1
  rw [hvalue]
  exact hcode.recoveredPlaneInput_evaluate P code hclosed

end SymPlGH.Bridge
