module

public import SymPlGH.Problem.CompletedEntranceMeasuredRibbons

/-!
# The exact exterior contacts of a completed comparison

Only the two original directed half-ribbon banks meet the original
midpoint plate. The local placement reads those actual fine strands;
it leaves their exterior curves and their literal sockets fixed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane} (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)) (e : E)
  (row : NumberedRimCapMeasure (plate (Sum.inr e)).chart (outgoingRibbonCap strip (Sum.inr e)))
  (apart : Pairwise fun a b => Disjoint (strip a).closedStrip (strip b).closedStrip)
  (width : E × Bool → ℕ)

/-- Each measured socket names the same original fine lane at
its actual directed midpoint endpoint. -/
theorem originalComparisonSocket_read (s : Bool) (i : Fin (width (e,s))) :
    (fineRibbonDrawing strip apart width).point
      (⟨(e,s),ribbonCapLane (row.reverseCap (comparisonArm G e s)) i⟩,s) =
        originalComparisonSocket strip e row s i :=
  fineRibbonDrawing_point strip apart width (e,s) _ s

variable {m n : ℕ} (clocks : ComparisonOutputClock strip e row m n)

/-- Expanding the two cap rows gives exactly the old contacts
whose ordered clocks will be used by the placement. -/
theorem ComparisonOutputClock.range_eq :
    range (roundRimTraversal (plate (Sum.inr e)).chart row.base ∘ clocks.time) =
      range (originalComparisonSocket strip e row true : Fin m → Plane) ∪
      range (originalComparisonSocket strip e row false : Fin n → Plane) := by
  apply Set.Subset.antisymm
  · rintro z ⟨i,rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Or.inl ⟨j,(clocks.firstPoint j).symm⟩
    · exact Or.inr ⟨j,(clocks.lastPoint j).symm⟩
  · rintro z (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨Fin.castAdd n i,clocks.firstPoint i⟩
    · exact ⟨Fin.natAdd m i,clocks.lastPoint i⟩

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
