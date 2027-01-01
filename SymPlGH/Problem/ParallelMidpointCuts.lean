module

public import SymPlGH.Problem.Ordered.OrderedEdgeCutsFromRows
public import SymPlGH.Problem.VertexDiskCurveContacts

/-!
# Cut each selected original wire once at its midpoint

The same midpoint is read in either directed orientation.
All selected cut vertices retain their original occurrence.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval PlaneDrawing Kasteleyn

variable {V E : Type} {G : MultiGraph V E}

namespace OrderedEdgeCuts

variable (kept : E → Bool)

theorem selectedHalf_increasing (e : E) :
    StrictMono (fun _ : Fin (kept e).toNat => (PlaneDrawing.half : I)) := by
  intro i j before
  have short : (kept e).toNat ≤ 1 := by cases kept e <;> decide
  have earlier : i.val < j.val := before
  have jBound := j.isLt
  omega

/-- Subdivide precisely the selected original occurrences. -/
def atSelectedHalves : OrderedEdgeCuts E :=
  ofSortedTimes (fun e => (kept e).toNat) (fun _ _ => PlaneDrawing.half)
    (selectedHalf_increasing kept) (fun _ _ => half_inside)

/-- Each selected edge is cut once and unselected edges are not cut. -/
theorem count_atSelectedHalves (e : E) : (atSelectedHalves kept).count e = (kept e).toNat := rfl

/-- The actual cut name of one selected old occurrence. -/
def selectedHalf (e : E) (chosen : kept e = true) : (atSelectedHalves kept).Cut :=
  ⟨e,⟨0,by simp [count_atSelectedHalves,chosen]⟩⟩

end OrderedEdgeCuts
end PlanarHom.MultiGraph
