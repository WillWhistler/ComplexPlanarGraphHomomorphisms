module

public import SymPlGH.Problem.Numbered.NumberedCellCut
public import SymPlGH.Problem.Numbered.NumberedCellCutSubdivision

/-!
# Match the installed cut to its measured path

The original graph's numbered darts supply the boundary midpoints.
The cut visits the measured cells in the printed order, and every
new vertex of the old subdivision lies at its own contact of that cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Bridge SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open PlanarHom MultiGraph Kasteleyn PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing PlanarityLRRealization Set unitInterval

variable {V E : Type} {G : MultiGraph V E} {code : MapCode} {well : code.WellFormed}
  (align : EdgeOccurrenceAlignment code well G) (D : PlaneDrawing G)

/-- The original midpoint of a numbered boundary dart. -/
def numberedBoundaryMidpoint (address : ℕ) : Plane :=
  if fits : address < code.dartCount then D.curve (align.dart ⟨address,fits⟩).1 PlaneDrawing.half else (0,0)

/-- The numbered boundary midpoint of dart `d` is the midpoint of the curve of the corresponding
    aligned dart. -/
@[simp] theorem numberedBoundaryMidpoint_read (d : Fin code.dartCount) :
    numberedBoundaryMidpoint align D d.val = D.curve (align.dart d).1 PlaneDrawing.half :=
  dite_eq_left d.isLt

variable [Fintype E] [DecidableEq E]
  (allow : Fin code.dartCount → Bool) (start target : NumericFace code)
  (connected : Relation.ReflTransGen (PermittedFaceStep code well allow) start target) (gate : ℕ)

private abbrev chosenRoute :=
  namedMapCellRouteProgram.run ((code.checkerboardMoveRows,List.ofFn allow),start.val.val,target.val.val)

local notation "route" => chosenRoute allow start target
local notation "count" => List.length (Prod.snd (chosenRoute allow start target))
local notation "visit" => numberedCellVisit (Prod.snd (chosenRoute allow start target)) target.val.val

attribute [local irreducible] namedMapCellRouteProgram numberedCellCutSubdivisionProgram

end SymPlGH.Record
