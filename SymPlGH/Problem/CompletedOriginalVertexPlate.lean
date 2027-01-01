module

public import SymPlGH.Problem.CompletedEntranceLivePlate
public import SymPlGH.Problem.Entrance.EntranceOriginalVertexPorts
public import SymPlGH.Problem.Native.NativeRailOrderedTemplate
public import SymPlGH.Problem.Ordered.OrderedMeasuredRimPatch
/-!
# A completed original owner on its unchanged measured disc

The original fine contacts retain their full directed names.
Both bank input words occupy the open measured gap before those
contacts in the exact completed contour.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  {regions : V ⊕ E → Set Plane} {plate : ∀ v, ExactDrawingVertexDisk D v (regions v)}
  {bands : E × Bool → Set Plane}
  (strip : ∀ a, ExactDrawingEdgeStrip plate a (bands a))
  (apart : Pairwise fun a b => Disjoint (strip a).closedStrip (strip b).closedStrip)
  (width : E × Bool → ℕ) (v : V)
  (row : NumberedRimCapMeasure (plate (Sum.inl v)).chart (outgoingRibbonCap strip (Sum.inl v)))

local notation "Port" => EntranceSitePort G width (.inl v)
local notation "outside" => fineRibbonDrawing strip apart width
local notation "disk" => (plate (.inl v)).disk
local notation "chart" => (plate (.inl v)).chart
local notation "oldPoint" => fun p : Port => (outside).point (p.val,!p.val.1.2)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {Idx U : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx] {lc rc : Idx ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)
  (name : Fin state.arity ≃ EntranceSitePort G width (.inl v))

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
