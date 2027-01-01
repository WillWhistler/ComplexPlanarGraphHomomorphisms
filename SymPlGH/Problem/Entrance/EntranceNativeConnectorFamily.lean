module

public import SymPlGH.Problem.Entrance.EntranceNativePieces
public import SymPlGH.Problem.Entrance.EntrancePlacedVacuumConnectors

/-!
# Read every connector endpoint in the actual native pieces

The original half-lane follows its original strip direction. The four
added rails at a comparison run from the selected marked sources to the
comparison inputs, with the same local graph and port addresses.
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

/-- The actual drawing of each native role retains its original
geometry and exact marked graph. -/
def entrancePieceDrawing : ∀ c : EntrancePaidSite V E, PlaneDrawing
    ((entranceNativeGraph A row width J arity old).localGraph c)
  | .inl v => originalDrawing v
  | .inr (.inl e) => entranceComparisonDrawing A row width J arity old e (placed e).drawing
  | .inr (.inr (e,false)) => entranceLeftVacuumDrawing A row width J arity old e (sources e).leftSource
  | .inr (.inr (e,true)) => entranceRightVacuumDrawing A row width J arity old e (sources e).rightSource

/-- The old connectors are the actual fine lanes. The added
ones use the exact directed input intervals of the same plate. -/
def entranceConnector (radius : ℝ) : EntranceSharedRail width → C(unitInterval,Plane)
  | .inl lane => (fineRibbonDrawing A.strip A.strips width).curve lane
  | .inr (e,b,i) => completedVacuumConnector (A.vertex (Sum.inr e)).rayAligned.chart (row e).base
      (comparison_input_gap A.strip e (row e)) radius b i

end SymPlGH.TwoSorted.NativeSourceOneRoster
