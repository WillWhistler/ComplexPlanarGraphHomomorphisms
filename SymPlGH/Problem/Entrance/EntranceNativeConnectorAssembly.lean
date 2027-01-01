module

public import SymPlGH.Problem.Entrance.EntranceNativeConnectorFamily
public import SymPlGH.Problem.ClosedDiskSimultaneousCollars

/-!
# Assemble the comparison and vacuum pieces with the original vertices

The native graph contracts exactly the original fine and added vacuum
rails. All connector geometry is on the same subdivided atlas. The
retained vertex marks prescribe the actual other ends of the old rails.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn Set unitInterval SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I₀ U : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] {lc rc : I₀ ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e, NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr e)))
  (width : E × Bool → ℕ)
  {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true) + width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (EntranceSitePort G width (.inl v))
    (entranceRailShore A row width J arity ∘ entranceSeam G width (.inl v)))

variable (originalDrawing : ∀ v : V, PlaneDrawing ((entranceNativeGraph A row width J arity old).localGraph
    (Sum.inl v : EntrancePaidSite V E)))
  (placed : ∀ e, PlacedComparisonOnOriginalStrips (J e) A.strip e (row e) A.strips width (arity e))
  {radius : ℝ} (sources : ∀ e, PlacedVacuumConnectors (placed e) radius)

local notation "drawingAt" => entrancePieceDrawing A row width J arity old originalDrawing placed sources
local notation "railCurve" => entranceConnector A row width radius
local notation "outside" => fineRibbonDrawing A.strip A.strips width
def entranceWideDisks (radius : ℝ) :=
  homeomorphicClosedDiskAtRadius (fun v => (A.vertex v).rayAligned.chart) (fun _ => radius)

local notation "wideDisk" => entranceWideDisks A radius

variable (wide : 1 < radius)
  (disks : Pairwise fun i j : V ⊕ E => Disjoint
    (entranceWideDisks A radius i) (entranceWideDisks A radius j))
  (originalIn : ∀ v, (originalDrawing v).support ⊆ (A.vertex (Sum.inl v)).rayAligned.disk)

end SymPlGH.TwoSorted.NativeSourceOneRoster
