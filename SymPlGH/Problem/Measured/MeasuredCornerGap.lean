module

public import SymPlGH.Problem.Measured.MeasuredPlaneDrawing

/-!
# The measured gap of two consecutive original ports

The next port of the literal row leaves no other port between
it and its predecessor. In the measured drawing the same claim
keeps the row's globally chosen direction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom MultiGraph Kasteleyn PlanarityLRRealization CirclePoleChart
open MultiGraph.PolygonalDrawing.TwoSidedStripData (HostDart)
open SymPlGH.Source SymPlGH.Source.Permutation

variable {n : ℕ}

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)]
variable {R : RotationRows G} {v : V} {h : Dart E → ℝ}

/-- Distinct literal ports of the same measured row have different
actual outgoing unit directions. -/
theorem MeasuredPlaneDrawing.portRay_injective (D : MeasuredPlaneDrawing R) (v : V) :
    Function.Injective (fun a : HostDart G v => D.ray a.val) := by
  intro a b same
  let A := D.row v
  let ports := rowPort R v
  let i := ports.symm a
  let j := ports.symm b
  change D.ray a.val = D.ray b.val at same
  have edges : D.dartHeight a.val = D.dartHeight b.val := by
    change height (D.pole (G.dartPair a.val).1) (D.ray a.val) = height (D.pole (G.dartPair b.val).1) (D.ray b.val)
    rw [a.property,b.property,same]
  have iRead : (R.row v).get i = a.val := congrArg Subtype.val (ports.apply_symm_apply a)
  have jRead : (R.row v).get j = b.val := congrArg Subtype.val (ports.apply_symm_apply b)
  apply ports.symm.injective
  exact A.rank.injective (A.increasing.injective ((A.reads i).trans
    ((congrArg D.dartHeight iRead).trans (edges.trans ((congrArg D.dartHeight jRead).symm.trans (A.reads j).symm)))))

end SymPlGH.Bridge.RotationWheel
