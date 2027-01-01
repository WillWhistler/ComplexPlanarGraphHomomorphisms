module

public import SymPlGH.Problem.Entrance.EntranceVacuumConnectorGeometry
public import SymPlGH.Problem.CompletedEntranceVacuumAttachment

/-!
# Install both actual paid sources beyond their four connectors

The completed owner and each source keep their own graph occurrences.
The connector certificate preserves the original outside drawing and
records the exact marked endpoint of every added rail.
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
  {state : EntranceState source one} {J : EntranceCompletion DL DR state}

section General

variable (owner : PlaneDrawing J.completedGraph) (H : Plane ≃ₜ Plane) (base : Circle)
  {lo hi : unitInterval} (gap : lo < hi) (radius : ℝ) (external : Set Plane)

/-- The two actual bank drawings and the cuts of the same placed
owner satisfy the joint native connector geometry. -/
structure PlacedVacuumSources where
  rightSource : PlaneDrawing (DR.paidVacuumGraph J.rightLabel)
  leftSource : PlaneDrawing (DL.paidVacuumGraph J.leftLabel)
  rightAt : ∀ i, rightSource.point (DR.paidVacuumPorts J.rightLabel i) =
    completedVacuumConnector H base gap radius true i 0
  leftAt : ∀ i, leftSource.point (DL.paidVacuumPorts J.leftLabel i) =
    completedVacuumConnector H base gap radius false i 0
  disjointSources : Disjoint leftSource.support rightSource.support
  rightApart : Disjoint rightSource.support owner.support
  leftApart : Disjoint leftSource.support owner.support
  sourcesOutside : Disjoint (rightSource.support ∪ leftSource.support) external
  avoidsSources : ∀ b i t, Inside t →
    completedVacuumConnector H base gap radius b i t ∉
      rightSource.support ∪ leftSource.support
  avoidsOwner : ∀ b i t, Inside t →
    completedVacuumConnector H base gap radius b i t ∉
      owner.support
  avoidsStrips : ∀ b i t,
    completedVacuumConnector H base gap radius b i t ∉
      external
  sourceBounds : (rightSource.support ∪ leftSource.support) ∪ owner.support ⊆
    H '' Metric.closedBall (0 : Plane) radius
  connectorBounds : ∀ b i t,
    completedVacuumConnector H base gap radius b i t ∈
      H '' Metric.closedBall (0 : Plane) radius

end General

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane} {strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a)} {e : E}
  {row : NumberedRimCapMeasure (plate (Sum.inr e)).chart (outgoingRibbonCap strip (Sum.inr e))}
  {apart : Pairwise fun a b => Disjoint (strip a).closedStrip (strip b).closedStrip}
  {width : E × Bool → ℕ} {arity : state.arity = width (e,true)+width (e,false)}
  (owner : PlacedComparisonOnOriginalStrips J strip e row apart width arity)
  (radius : ℝ)

/-- The two paid source drawings for the previously placed
original comparison, with the same original-strip support. -/
abbrev PlacedVacuumConnectors :=
  PlacedVacuumSources owner.drawing (plate (Sum.inr e)).chart row.base
    (comparison_input_gap strip e row) radius (fineRibbonDrawing strip apart width).support

/-- The same connector targets are the original paid owner's
right and left marked inputs. -/
theorem vacuumConnector_ownerInputs (i : Fin 2) :
    let H := (plate (Sum.inr e)).chart
    let gap := comparison_input_gap strip e row
    completedVacuumConnector H row.base gap radius true i 1 = owner.drawing.point (J.completedRightPort i) ∧
      completedVacuumConnector H row.base gap radius false i 1 = owner.drawing.point (J.completedLeftPort i) := by
  intro H gap
  exact ⟨(completedVacuumConnector_one H row.base gap radius true i).trans (owner.inputRight i).symm,
    (completedVacuumConnector_one H row.base gap radius false i).trans (owner.inputLeft i).symm⟩

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
