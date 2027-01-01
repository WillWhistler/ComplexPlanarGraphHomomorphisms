module

public import SymPlGH.Bridge.SingleRightDynamicSize

/-!
# Costed dynamic fold and its final source query

The standard TM2 fold runs on encoded host and gadget words. With one
marker per initial foreign row, its final host word is exactly the
source-palette code certified by the marker semantics. The official
Holant value retains the exact scalar and free-circle factors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold

variable {d : ℕ} {width : ℕ} (P : Presentation d)
  (short : Statement.Signature P.K d)
  (hwidth : short.arity = width)
  (host : ClosedPalettePlaneCode (P.palette.extend [] [short]))
  (gadget : AdjoinedGadgetRealization P [] [short] width
    (true, P.palette.right.length))

/-- The costed fold emits the same complete physical host code as the
semantic marker fold. The output still retains its encoded gadget word. -/
theorem singleRightDynamicFoldProgram_finalCode :
    ((singleRightDynamicFoldProgram P).run
      (singleRightDynamicStateOfHost P short hwidth host gadget,
        List.replicate
          (foreignVertexCount P.palette host.code) ())).val.1 =
      (singleRightMarkerFinal P short hwidth gadget host).code := by
  let markers := List.replicate
    (foreignVertexCount P.palette host.code) ()
  have hagree := singleRightDynamicStateOfHost_after
    P short hwidth host gadget markers
  have hcode := congrArg
    (fun state : SingleRightDynamicState P width => state.val.1) hagree
  change (stateAfter
      (fun pair : SingleRightDynamicState P width × Unit => pair.1.step)
      (singleRightDynamicStateOfHost P short hwidth host gadget)
      markers).val.1 =
    (singleRightStateAfter P short hwidth gadget host markers).code
    at hcode
  rw [singleRightDynamicFoldProgram_run]
  calc
    _ = (singleRightStateAfter P short hwidth gadget host
        markers).code := hcode
    _ = (singleRightMarkerFinal P short hwidth gadget host).code := by
      exact (singleRightMarkerFinal_code P short hwidth gadget host).symm

end SymPlGH.Bridge
