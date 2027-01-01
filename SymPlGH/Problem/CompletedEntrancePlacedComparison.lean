module

public import SymPlGH.Problem.CompletedEntranceOriginalContacts

/-!
# Place the selected comparison on the actual old strips

The outside drawing is the fine drawing of the original old strips.
Its two directed arms prescribe the exact output clocks of the
completed owner. The input rail points are on that same plate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I₀ U : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] {lc rc : I₀ ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane} (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)) (e : E)
  (row : NumberedRimCapMeasure (plate (Sum.inr e)).chart (outgoingRibbonCap strip (Sum.inr e)))
  (apart : Pairwise fun a b => Disjoint (strip a).closedStrip (strip b).closedStrip)
  (width : E × Bool → ℕ)

/-- The open rim interval from the measured base to the first old cap. -/
theorem comparison_input_gap : (0 : unitInterval) < comparisonInputEnd strip e row :=
  (row.firstInside (row.label.symm (comparisonArm G e true))).1

/-- A marked placement keeping both original fine output banks
and the two new vacuum inputs in their specified order. -/
structure PlacedComparisonOnOriginalStrips
    (arity : state.arity = width (e,true) + width (e,false)) where
  drawing : PlaneDrawing J.completedGraph
  outputFirst : ∀ i : Fin (width (e,true)),
    drawing.point (J.completedOutputPort (Fin.cast arity.symm (Fin.castAdd _ i))) =
      (fineRibbonDrawing strip apart width).point
        (⟨(e,true),ribbonCapLane (row.reverseCap (comparisonArm G e true)) i⟩,true)
  outputLast : ∀ i : Fin (width (e,false)),
    drawing.point (J.completedOutputPort (Fin.cast arity.symm (Fin.natAdd _ i))) =
      (fineRibbonDrawing strip apart width).point
        (⟨(e,false),ribbonCapLane (row.reverseCap (comparisonArm G e false)) i⟩,false)
  inputRight : ∀ i : Fin 2, drawing.point (J.completedRightPort i) =
    roundRimTraversal (plate (Sum.inr e)).chart row.base
      (completedInputTime (comparison_input_gap strip e row) (Fin.castAdd 2 i).rev)
  inputLeft : ∀ i : Fin 2, drawing.point (J.completedLeftPort i) =
    roundRimTraversal (plate (Sum.inr e)).chart row.base
      (completedInputTime (comparison_input_gap strip e row) (Fin.natAdd 2 i).rev)
  sites : ∀ v, drawing.point v ∈ homeomorphicClosedDisk (plate (Sum.inr e)).chart
  privateSites : ∀ v ∉ range J.owner.placed.gadget.ports,
    drawing.point v ∈ interior (homeomorphicClosedDisk (plate (Sum.inr e)).chart)
  curves : ∀ f t, Inside t → drawing.curve f t ∈ interior (homeomorphicClosedDisk (plate (Sum.inr e)).chart)
  shared : drawing.support ∩ (fineRibbonDrawing strip apart width).support =
    range (originalComparisonSocket strip e row true : Fin (width (e,true)) → Plane) ∪
    range (originalComparisonSocket strip e row false : Fin (width (e,false)) → Plane)

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
