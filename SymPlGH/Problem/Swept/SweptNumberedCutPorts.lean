module

public import SymPlGH.Problem.Swept.SweptNumberedCutMap
public import SymPlGH.Problem.Ordered.OrderedCutIncidences
/-!
# The actual collar ports keep their paid addresses

An exposed port is numbered at its named rim end. If that end
is an issued contact the number and gate occur together in the
original contact's ledger row.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set Kasteleyn PlaneDrawing PlanarityLRRealization
open SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.Bridge.RotationWheel

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} {W : Plane ≃ₜ Plane}
  (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E) (gateNumber : B ↪ ℕ)

/-- The original directed piece pointing into the cell at this rim end. -/
def cutPortDart (p : (M.cuts.drawing D).SweptCutPort W) : Dart M.cuts.Piece :=
  (p.val.1.1,!p.val.1.2)

/-- A collar port uses the outgoing flag at its original named
rim contact, keeping the two ends of an edge separate. -/
def cutPortNumber : (M.cuts.drawing D).SweptCutPort W ↪ Fin (code.dartCount+2*Nat.card M.cuts.Cut) where
  toFun p := M.cutDartNumber align edges (M.cutPortDart p)
  inj' p q equal := by
    have same := (M.cutDartNumber align edges).injective equal
    have index := congrArg (fun d : Dart M.cuts.Piece => d.1) same
    change p.val.1.1 = q.val.1.1 at index
    have endRead : p.val.1.2 = q.val.1.2 := Bool.not_injective (congrArg Prod.snd same)
    have forward := (SweptCutPort.read _ W M.clear p).1
    have forward' := (SweptCutPort.read _ W M.clear q).1
    apply Subtype.ext
    exact Prod.ext (Prod.ext index endRead) (forward.trans (endRead.trans forward'.symm))

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
