module

public import SymPlGH.Problem.Ordered.OrderedEdgeCutsFromRows
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport
public import SymPlGH.Problem.Swept.SweptWindowOriginalDrawing

/-!
# Slice the complete drawing at named single rim contacts

A printed occurrence has either one strict gate time or no cut.
The resulting edge pieces miss the rim throughout their open
intervals, and each new mark is at its literal old curve point.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Set unitInterval

variable {E : Type} (contact : E → Option {t : I // Inside t})

def contactTimes (e : E) : List {t : I // Inside t} := (contact e).toList

theorem contact_times_ordered (e : E) :
    StrictMono (fun i : Fin (contactTimes contact e).length => ((contactTimes contact e).get i).val) := by
  intro i j early
  have wi := i.isLt
  have wj := j.isLt
  have small : (contactTimes contact e).length ≤ 1 := by
    unfold contactTimes
    cases contact e <;> simp
  change i.val < j.val at early
  omega

/-- One optional strict cut on every old directed occurrence. -/
def ofOptionalContact : OrderedEdgeCuts E :=
  ofSortedTimes (fun e => (contactTimes contact e).length)
    (fun e i => ((contactTimes contact e).get i).val) (contact_times_ordered contact)
    (fun e i => ((contactTimes contact e).get i).prop)

variable {V : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (H : Plane ≃ₜ Plane)

end PlanarHom.MultiGraph.OrderedEdgeCuts
