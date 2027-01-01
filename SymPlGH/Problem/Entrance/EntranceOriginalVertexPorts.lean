module

public import SymPlGH.Problem.Entrance.EntranceSeamIncidences
public import SymPlGH.Problem.Original.OriginalRibbonExteriorCut

/-!
# Read the actual shared lane names around an old vertex

The original measured cap row determines every fine endpoint.
Dropping the endpoint bit keeps the unique original half-lane at
this vertex, with the bit recovered from its physical direction.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane}
  (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)) (width : E × Bool → ℕ) (v : V)
  (row : NumberedRimCapMeasure (plate (Sum.inl v)).chart (outgoingRibbonCap strip (Sum.inl v)))

theorem tail_on_original (lane : EntranceFineLane width) (side : Bool) :
    (G.subdivide.dartPair (lane.1,side)).1 = Sum.inl v ↔
      entranceOldEndpoint G width lane = v ∧ side = !lane.1.2 := by
  obtain ⟨⟨e,b⟩,i⟩ := lane
  cases b <;> cases side <;> simp [MultiGraph.dartPair,MultiGraph.subdivide,entranceOldEndpoint]

abbrev widthAt := ∑ i, width (row.label i).val.1
abbrev EntranceOriginalVertexPorts.Port := EntranceSitePort G width (Sum.inl v)
open EntranceOriginalVertexPorts

def oldFinePortRead (i : Fin (widthAt strip width v row)) : Port (G := G) width v :=
  let p := fineRibbonPorts strip width (Sum.inl v) row i
  ⟨p.1,((tail_on_original (G := G) width v p.1 p.2).mp
    ((mem_range_fineRibbonPorts strip width (Sum.inl v) row p).mp (mem_range_self i))).1⟩

/-- The actual old cyclic sockets enumerate precisely the old
ports owned by this vertex in the original shared-end table. -/
def originalVertexPortOrder : Fin (widthAt strip width v row) ≃ Port (G := G) width v :=
  Equiv.ofBijective (oldFinePortRead strip width v row) ⟨by
    intro i j equal
    let p := fineRibbonPorts strip width (Sum.inl v) row i
    let q := fineRibbonPorts strip width (Sum.inl v) row j
    have first : p.1 = q.1 := congrArg Subtype.val equal
    have endpoint (k : Fin (widthAt strip width v row)) :=
      (mem_range_fineRibbonPorts strip width (Sum.inl v) row (fineRibbonPorts strip width (Sum.inl v) row k)).mp
        (mem_range_self k)
    have pSide := ((tail_on_original (G := G) width v p.1 p.2).mp (endpoint i)).2
    have qSide := ((tail_on_original (G := G) width v q.1 q.2).mp (endpoint j)).2
    exact (fineRibbonPorts strip width (Sum.inl v) row).injective
      (Prod.ext first (pSide.trans ((congrArg (fun lane : EntranceFineLane width => !lane.1.2) first).trans qSide.symm))), by
    intro p
    let flag := (p.val,!p.val.1.2)
    have tail : (G.subdivide.dartPair (flag.1.1,flag.2)).1 = Sum.inl v :=
      (tail_on_original (G := G) width v p.val flag.2).mpr ⟨p.property,rfl⟩
    obtain ⟨i,read⟩ := (mem_range_fineRibbonPorts strip width (Sum.inl v) row flag).mpr tail
    exact ⟨i,Subtype.ext (congrArg Prod.fst read)⟩⟩

end SymPlGH.TwoSorted.NativeSourceOneRoster
