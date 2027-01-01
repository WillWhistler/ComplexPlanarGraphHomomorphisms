module

public import SymPlGH.Problem.CompletedEntranceLivePlate
public import SymPlGH.Problem.Original.OriginalRibbonFineSockets
public import SymPlGH.Problem.Swept.SweptMidpointReversal

/-!
# Use the actual old strip contacts at the comparison plate

The output contact times are measured on the two existing half-ribbon
strips. The two vacuum input cuts fit before their original positive
output order, in the open gap on that same plate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval

/-- The comparison arm of an edge side. -/
def comparisonArm {V E : Type} (G : MultiGraph V E) (e : E) (s : Bool) :
    {a : Dart (E × Bool) // (G.subdivide.dartPair a).1 = .inr e} :=
  ⟨midpointOutgoing e s,midpointOutgoing_tail e s⟩

/-- A port keeps the lane of the actual old ribbon in the
positive measured order of its own cap. -/
def originalComparisonSocket {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
    {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
    {bands : E × Bool → Set Plane} (strips : ∀ a, ExactDrawingEdgeStrip plate a (bands a))
    (edge : E) (read : NumberedRimCapMeasure (plate (Sum.inr edge)).chart
      (outgoingRibbonCap strips (Sum.inr edge))) {m : ℕ} (s : Bool) (i : Fin m) : Plane :=
  let a := comparisonArm G edge s
  outgoingRibbonCap strips (Sum.inr edge) a
    (ExactDrawingEdgeStrip.fineCapParameter (ribbonCapLane (read.reverseCap a) i))

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane}

/-- The first old contact leaves an open interval for the two new input cuts. -/
def comparisonInputEnd (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)) (e : E)
    (row : NumberedRimCapMeasure (plate (Sum.inr e)).chart (outgoingRibbonCap strip (Sum.inr e))) :
    unitInterval :=
  row.first (row.label.symm (comparisonArm G e true))

/-- Both measured old cap rows on the same original comparison plate. -/
structure ComparisonOutputClock (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)) (e : E)
    (row : NumberedRimCapMeasure (plate (Sum.inr e)).chart (outgoingRibbonCap strip (Sum.inr e)))
    (m n : ℕ) where
  time : Fin (m+n) → unitInterval
  increasing : StrictMono time
  inside : ∀ i, Inside (time i)
  after : ∀ i, comparisonInputEnd strip e row ≤ time i
  firstPoint : ∀ i : Fin m,
    roundRimTraversal (plate (Sum.inr e)).chart row.base (time (Fin.castAdd n i)) =
      originalComparisonSocket strip e row true i
  lastPoint : ∀ i : Fin n,
    roundRimTraversal (plate (Sum.inr e)).chart row.base (time (Fin.natAdd m i)) =
      originalComparisonSocket strip e row false i

variable (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)) (e : E)
  (row : NumberedRimCapMeasure (plate (Sum.inr e)).chart (outgoingRibbonCap strip (Sum.inr e)))

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
