module

public import SymPlGH.Problem.NativeFine.NativeFineRibbonConnector
public import SymPlGH.Problem.CompletedEntranceMeasuredRibbons

/-!
# The actual named ends of the completed entrance seams

Every old fine lane keeps its half-edge occurrence and its transverse
slot. Each new rail names its own original midpoint, bank and port.
The original vertex, comparison and vacuum occurrences give exactly
two endpoints for every shared rail.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing

variable {V E : Type} (G : MultiGraph V E) (width : E × Bool → ℕ)

/-- The fine lanes of the entrance. -/
abbrev EntranceFineLane := Σ a : E × Bool, Fin (width a)
/-- The sites of the entrance: vertices, edges and edge sides. -/
abbrev EntrancePaidSite (V E : Type) := V ⊕ (E ⊕ (E × Bool))
/-- The shared rails of the entrance. -/
abbrev EntranceSharedRail := (EntranceFineLane width) ⊕ (E × Bool × Fin 2)

/-- The original endpoint of each half-edge is fixed by its
original direction, including the two halves of a loop. -/
def entranceOldEndpoint (lane : EntranceFineLane width) : V :=
  if lane.1.2 then G.dst lane.1.1 else G.src lane.1.1

/-- Original sites use their own retained fine endpoints. A
comparison has its four attached bank rails and both old banks. -/
def EntranceSitePort : EntrancePaidSite V E → Type
  | .inl v => {lane : EntranceFineLane width // entranceOldEndpoint G width lane = v}
  | .inr (.inl edge) => (Bool × Fin 2) ⊕ (Σ side : Bool, Fin (width (edge,side)))
  | .inr (.inr _) => Fin 2

/-- Count endpoints in the physical direction of the old strip.
New rails run from a bank output to the completed owner's input. -/
def entranceEndAddress : ((c : EntrancePaidSite V E) × EntranceSitePort G width c) → EntranceSharedRail width × Bool
  | ⟨.inl _,p⟩ => (.inl p.val,p.val.1.2)
  | ⟨.inr (.inl edge),.inl (bank,i)⟩ => (.inr (edge,bank,i),true)
  | ⟨.inr (.inl edge),.inr ⟨side,i⟩⟩ => (.inl ⟨(edge,side),i⟩,!side)
  | ⟨.inr (.inr (edge,bank)),i⟩ => (.inr (edge,bank,i),false)

def endpointAt : EntranceSharedRail width × Bool → (c : EntrancePaidSite V E) × EntranceSitePort G width c
  | (.inl ⟨(edge,false),i⟩,false) => ⟨.inl (G.src edge),⟨⟨(edge,false),i⟩,rfl⟩⟩
  | (.inl ⟨(edge,false),i⟩,true) => ⟨.inr (.inl edge),.inr ⟨false,i⟩⟩
  | (.inl ⟨(edge,true),i⟩,false) => ⟨.inr (.inl edge),.inr ⟨true,i⟩⟩
  | (.inl ⟨(edge,true),i⟩,true) => ⟨.inl (G.dst edge),⟨⟨(edge,true),i⟩,rfl⟩⟩
  | (.inr (edge,bank,i),false) => ⟨.inr (.inr (edge,bank)),i⟩
  | (.inr (edge,bank,i),true) => ⟨.inr (.inl edge),.inl (bank,i)⟩

/-- The two ends are those of the literal old lane or the literal
paid bank rail. This equivalence also counts repeated old endpoints
by their original edge occurrences. -/
def entranceEnds : ((c : EntrancePaidSite V E) × EntranceSitePort G width c) ≃ EntranceSharedRail width × Bool where
  toFun := entranceEndAddress G width
  invFun := endpointAt G width
  left_inv := by
    rintro ⟨c,p⟩
    rcases c with v | (edge | ⟨edge,bank⟩)
    · change {lane : EntranceFineLane width // entranceOldEndpoint G width lane = v} at p
      obtain ⟨⟨⟨edge,side⟩,i⟩,attached⟩ := p
      subst v
      cases side <;> rfl
    · change (Bool × Fin 2) ⊕ (Σ side : Bool, Fin (width (edge,side))) at p
      rcases p with ⟨bank,i⟩ | ⟨side,i⟩
      · rfl
      · cases side <;> rfl
    · rfl
  right_inv := by
    rintro ⟨lane,endSide⟩
    rcases lane with ⟨⟨edge,side⟩,i⟩ | ⟨edge,bank,i⟩
    · cases side <;> cases endSide <;> rfl
    · cases endSide <;> rfl

/-- The shared name of a port is its rail, forgetting only which
of the two original ends it is. -/
def entranceSeam (c : EntrancePaidSite V E) (p : EntranceSitePort G width c) : EntranceSharedRail width :=
  (entranceEnds G width ⟨c,p⟩).1

end SymPlGH.TwoSorted.NativeSourceOneRoster
