module

public import SymPlGH.Problem.Swept.SweptNumberedNaturalBody
public import SymPlGH.Problem.Swept.SweptSharedComponentRim
public import SymPlGH.Problem.Body.BodyClosedComponents

/-!
# The cleared old network on one original swept rim

Each connected cap is read on its prescribed subword of the
same rim. Closed components enter their unit values and the
other components enter at the actual noninterleaving gaps.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn BodyContour SymPlGH SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  [Finite V] [Finite E] [DecidableEq (D.SweptRegionLabel W)]

/-- Precisely the components having an installed site in the
chosen swept region, including components without a lead. -/
def sweptActiveComponents : Finset (D.SweptRegionLabel W) :=
  (D.sweptRegionBody W).vertices.toFinite.toFinset.image (D.sweptRegionLabel W)

/-- A label is an active component exactly when some vertex of the swept body has it. -/
theorem mem_sweptActiveComponents (j : D.SweptRegionLabel W) :
    j ∈ D.sweptActiveComponents W ↔ ∃ v ∈ (D.sweptRegionBody W).vertices, D.sweptRegionLabel W v = j := by
  simp only [sweptActiveComponents,Finset.mem_image,Set.Finite.mem_toFinset]

variable {D W}

/-- The component of a cut port is active. -/
theorem cutComponent_active (p : D.SweptCutPort W) : D.sweptCutComponent W p ∈ D.sweptActiveComponents W :=
  (D.mem_sweptActiveComponents W _).mpr ⟨_,p.prop.1,rfl⟩

variable [DecidableEq E] [DecidableEq (D.SweptCutPort W)]
  {clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W)}
  {rimOrder : D.SweptWindowRimRow W} (rim : D.SweptSharedComponentRim W clear rimOrder)
  {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}
  {kind : Dart (E × Bool) → C} {pass : ∀ a, Passages host (kind a)}
  (pairings : ∀ e : E × Bool, ∀ s : Bool, ExactPairing (kind (e,!s)) (kind (e,s)))

local notation "Port" => Dart (E × Bool) ⊕ D.SweptCutPort W
local notation "component" => D.sweptCutComponent W
local notation "capKind" => kind ∘ D.sweptCapOriginalDart W
local notation "capPass" => fun a => pass (D.sweptCapOriginalDart W a)
local notation "rimKind" => fun p : D.SweptCutPort W => kind (Subtype.val p)
local notation "rimPass" => fun p : D.SweptCutPort W => pass (Subtype.val p)

/-- The actual measured tensor of a named component, with its
linear exterior order taken from the common old rim. -/
structure SweptRimNaturalComponent (j : D.SweptRegionLabel W) where
  root : V ⊕ E
  live : root ∈ (D.sweptRegionBody W).vertices
  name : D.sweptRegionLabel W root = j
  cap : D.SweptRegionCapPlacement W root
  coupons : NaturalRibbonCoupons cap.plates cap.bands (D.sweptRegionComponent W root).vertices kind pass
  body : NaturalSweptRegionBody pairings cap coupons
  exterior : cap.contour.exteriorWord = componentWord component rim.word j

namespace SweptRimNaturalComponent

variable {rim pairings} {j : D.SweptRegionLabel W} (piece : SweptRimNaturalComponent (host := host) (pass := pass) rim pairings j)

/-- The local cleared state uses the original ordered exterior
ports of this component, in the common rim's labels. -/
def state (close : tensorWord capKind piece.cap.contour.ports ⟶ tensorWord capKind piece.cap.contour.exteriorPorts) :
    𝟙_ C ⟶ tensorWord rimKind (componentWord component rim.word j) :=
  piece.body.uncapped ≫ close ≫ (tensorWordRelabel capKind Sum.inr piece.cap.contour.exteriorWord).hom ≫
    eqToHom (congrArg (tensorWord rimKind) piece.exterior)

omit [Finite V] [Finite E] in
/-- If the uncapped body followed by the closing map is natural, so is the piece state for the
    component word. -/
theorem state_natural
    {close : tensorWord capKind piece.cap.contour.ports ⟶ tensorWord capKind piece.cap.contour.exteriorPorts}
    (natural : Natural (unit host) (wordPassages capKind capPass piece.cap.contour.exteriorPorts)
      (piece.body.uncapped ≫ close)) :
    Natural (unit host) (wordPassages rimKind rimPass (componentWord component rim.word j)) (piece.state close) := by
  rw [state,← Category.assoc piece.body.uncapped close]
  exact natural_comp natural (natural_comp
    (tensorWordRelabel_natural capKind capPass Sum.inr piece.cap.contour.exteriorWord)
    (tensorWord_eqToHom_natural rimKind rimPass piece.exterior))

end SweptRimNaturalComponent

variable {pairings}

end PlanarHom.MultiGraph.PlaneDrawing
