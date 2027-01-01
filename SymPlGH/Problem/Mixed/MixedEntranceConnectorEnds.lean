module

public import SymPlGH.Problem.Mixed.MixedEntrancePieces
public import SymPlGH.Problem.Mixed.MixedEntranceHostClearance
public import SymPlGH.Problem.Entrance.EntrancePlacedVacuumConnectors

/-!
# The mixed connectors attach at the actual retained port coordinates

The signed fine lanes and paid bank leads are drawn on the original
atlas. The host path joins the two original singleton lanes. Their
endpoints are the ports of the same literal query pieces.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion Set unitInterval
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I₀ U : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] {lc rc : I₀ ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {V E H : Type} {G : MultiGraph V (E ⊕ H)} {D : PlaneDrawing G.subdivide}
  (A : ExactRibbonAtlas D)
  (row : ∀ e : E, NumberedRimCapMeasure (A.vertex (Sum.inr (Sum.inl e))).rayAligned.chart
    (outgoingRibbonCap A.strip (Sum.inr (Sum.inl e))))
  (width : E × Bool → ℕ)
  {state : E → EntranceState source one} (J : ∀ e, EntranceCompletion DL DR (state e))
  (arity : ∀ e, (state e).arity = width (e,true)+width (e,false))
  (old : ∀ v, NativeOrderedRailPiece R (MixedEntrancePort G width (.inl v))
    (mixedEntranceRailShore A row width J arity ∘ mixedEntranceSeam G width (.inl v)))

local notation "N" => mixedEntranceGraph A row width J arity old
local notation "W" => mixedEntranceWidth (H := H) width
local notation "outside" => fineRibbonDrawing A.strip A.strips W
local notation "num[" e "]" => mixedEntranceComparisonPortNumber A row width arity e
local notation "typed[" e "]" => mixed_entrance_comparison_port_side A row width J arity e

variable (originalDrawing : ∀ v : V, PlaneDrawing ((mixedEntranceGraph A row width J arity old).localGraph (Sum.inl v)))
  (placed : ∀ e, PlacedComparisonOnOriginalStrips (J e) A.strip (.inl e) (row e) A.strips (mixedEntranceWidth width)
      (arity e))
  {radius : ℝ} (sources : ∀ e, PlacedVacuumConnectors (placed e) radius)

/-- These are the same actual local marked drawings on the
mixed seam graph. There is no local piece for a physical host. -/
def mixedEntrancePieceDrawing : ∀ c : EntrancePaidSite V E, PlaneDrawing ((N).localGraph c)
  | .inl v => originalDrawing v
  | .inr (.inl e) => namedEntranceCouponDrawing (J e).owner.placed.gadget (num[e]).symm typed[e] (placed e).drawing
  | .inr (.inr (e,false)) => namedEntranceCouponDrawing
    (DL.paidPacketVacuum (J e).leftLabel).placed.gadget (Equiv.refl _) _ (sources e).leftSource
  | .inr (.inr (e,true)) => namedEntranceCouponDrawing
    (DR.paidPacketVacuum (J e).rightLabel).placed.gadget (Equiv.refl _) _ (sources e).rightSource

/-- A signed old lane, a paid bank lead, or an original direct host
path in the same measured atlas. -/
def mixedEntranceConnector (radius : ℝ) : MixedEntranceRail (H := H) width → C(unitInterval,Plane)
  | .inl (.inl ⟨(e,b),i⟩) => (outside).curve ⟨(.inl e,b),i⟩
  | .inl (.inr (e,b,i)) => completedVacuumConnector (A.vertex (.inr (.inl e))).rayAligned.chart (row e).base
      (comparison_input_gap A.strip (.inl e) (row e)) radius b i
  | .inr h => (mixedHostRibbonPath A width h).toContinuousMap

local notation "drawing" => mixedEntrancePieceDrawing A row width J arity old originalDrawing placed sources
local notation "connector" => mixedEntranceConnector A row width radius

private theorem mixedEntranceConnector_namedEnd
    (oldMarks : ∀ v (p : EntranceSitePort G W (.inl v)),
      (originalDrawing v).point ((N).ports (.inl v) p) = (outside).point (p.val,!p.val.1.2))
    (p : (c : EntrancePaidSite V E) × MixedEntrancePort G width c) :
    let address := mixedEntranceEndAddress G width p
    connector address.1 (if address.2 then 1 else 0) = (drawing p.1).point ((N).ports p.1 p.2) := by
  rcases p with ⟨c,p⟩
  rcases c with v | (e | ⟨e,b⟩)
  · change {lane : EntranceFineLane W // entranceOldEndpoint G W lane = v} at p
    rcases p with ⟨⟨⟨(e|h),s⟩,j⟩,named⟩
    · have exactEnd := oldMarks v ⟨⟨(.inl e,s),j⟩,named⟩
      cases s
      · exact ((outside).curve_zero ⟨(.inl e,false),j⟩).trans exactEnd.symm
      · exact ((outside).curve_one ⟨(.inl e,true),j⟩).trans exactEnd.symm
    · change Fin 1 at j
      have zero : j = 0 := Fin.eq_zero j
      subst j
      have exactEnd := oldMarks v ⟨⟨(.inr h,s),(0 : Fin 1)⟩,named⟩
      cases s
      · exact (mixedHostRibbonPath A width h).source.trans exactEnd.symm
      · exact (mixedHostRibbonPath A width h).target.trans exactEnd.symm
  · change (Bool × Fin 2) ⊕ ((b : Bool) × Fin (width (e,b))) at p
    have concrete (p : MixedEntrancePort G width (.inr (.inl e))) :=
      namedEntranceCouponDrawing_port (J e).owner.placed.gadget (num[e]).symm typed[e] (placed e).drawing p
    rcases p with ⟨bank,i⟩ | ⟨bank,i⟩
    · cases bank
      · exact (vacuumConnector_ownerInputs (placed e) radius i).2.trans
          (by
            have port := concrete (.inl (false,i))
            change _ = (placed e).drawing.point ((J e).owner.placed.gadget.ports (num[e] (.inl (false,i)))) at port
            change _ = (placed e).drawing.point ((J e).owner.placed.gadget.ports
              (comparisonPortNumber A.strip (.inl e) (row e) W (arity e) (.inl (false,i)))) at port
            rw [comparisonPortNumber_left] at port
            exact port.symm)
      · exact (vacuumConnector_ownerInputs (placed e) radius i).1.trans
          (by
            have port := concrete (.inl (true,i))
            change _ = (placed e).drawing.point ((J e).owner.placed.gadget.ports (num[e] (.inl (true,i)))) at port
            change _ = (placed e).drawing.point ((J e).owner.placed.gadget.ports
              (comparisonPortNumber A.strip (.inl e) (row e) W (arity e) (.inl (true,i)))) at port
            rw [comparisonPortNumber_right] at port
            exact port.symm)
    · have exactEnd := (concrete (.inr ⟨bank,i⟩)).trans
          (comparisonPortNumber_atOriginalLane A.strip (.inl e) (row e) W (J e) (placed e) bank i)
      cases bank
      · exact ((outside).curve_one ⟨(.inl e,false),i⟩).trans exactEnd.symm
      · exact ((outside).curve_zero ⟨(.inl e,true),i⟩).trans exactEnd.symm
  · cases b
    · exact ((namedEntranceCouponDrawing_port (DL.paidPacketVacuum (J e).leftLabel).placed.gadget
        (Equiv.refl _) _ (sources e).leftSource p).trans ((sources e).leftAt p)).symm
    · exact ((namedEntranceCouponDrawing_port (DR.paidPacketVacuum (J e).rightLabel).placed.gadget
        (Equiv.refl _) _ (sources e).rightSource p).trans ((sources e).rightAt p)).symm

/-- Every assembled connector has the original measured ports of
its two incident pieces, including the original direct host ends. -/
theorem mixedEntranceConnector_ends
    (oldMarks : ∀ v (p : EntranceSitePort G W (.inl v)),
      (originalDrawing v).point ((N).ports (.inl v) p) = (outside).point (p.val,!p.val.1.2))
    (wire : MixedEntranceRail (H := H) width) (side : Bool) :
    let p := (mixedEntranceEnds G width).symm (wire,side)
    connector wire (if side then 1 else 0) = (drawing p.1).point ((N).ports p.1 p.2) := by
  intro p
  have address : mixedEntranceEndAddress G width p = (wire,side) :=
    (mixedEntranceEnds G width).apply_symm_apply (wire,side)
  have read := mixedEntranceConnector_namedEnd A row width J arity old originalDrawing placed sources oldMarks p
  dsimp only at read
  rw [address] at read
  exact read

end SymPlGH.TwoSorted.NativeSourceOneRoster
