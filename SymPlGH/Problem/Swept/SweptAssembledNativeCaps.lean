module

public import SymPlGH.Problem.Swept.SweptNaturalComponentRim
public import SymPlGH.Problem.Swept.SweptReversedNaturalCap

/-!
# Assemble the exact numbered cap states on one original boundary

Each connected component contributes its own typed cap history
in the marked direction. The region combines those exact states
in the order read on its original noninterleaving rim.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open CategoryTheory MonoidalCategory ExactPairing Set unitInterval
open Kasteleyn BodyContour SymPlGH SymPlGH.PhysicalPassage

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {W : Plane ≃ₜ Plane}
  [DecidableEq E] [DecidableEq (D.SweptCutPort W)] [DecidableEq (D.SweptRegionLabel W)]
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

/-- The exact local cap state on the given shared component word.
Its recorded cap history may come from either measured direction. -/
structure SweptRimNumberedState (edgeNumber : E × Bool ↪ ℕ) (portNumber : Port ↪ ℕ)
    (j : D.SweptRegionLabel W) where
  root : V ⊕ E
  live : root ∈ (D.sweptRegionBody W).vertices
  name : D.sweptRegionLabel W root = j
  cap : D.SweptRegionCapPlacement W root
  exterior : cap.contour.exteriorWord = componentWord component rim.word j
  state : 𝟙_ C ⟶ tensorWord capKind cap.contour.ports
  close : tensorWord capKind cap.contour.ports ⟶ tensorWord capKind cap.contour.exteriorPorts
  instructions :
    let printed := numberedBodyResidualRoster
      (cap.contour.remaining.toList.map edgeNumber,cap.contour.ports.map portNumber)
    NumberedNaturalCap capKind pairings cap.contour printed.2 close ∧
      printed.1 = cap.contour.exteriorPorts.map portNumber ∧ printed.2.length = cap.contour.remaining.card
  natural : Natural (unit host) (wordPassages capKind capPass cap.contour.exteriorPorts) (state ≫ close)

namespace SweptRimNumberedState

variable {rim pairings} {edgeNumber : E × Bool ↪ ℕ} {portNumber : (Dart (E × Bool) ⊕ D.SweptCutPort W) ↪ ℕ}
  {j : D.SweptRegionLabel W}
  (P : SweptRimNumberedState (host := host) (pass := pass) rim pairings edgeNumber portNumber j)

/-- The state of a rim component: the cap state closed and relabelled to its exterior word. -/
def rimState : 𝟙_ C ⟶ tensorWord rimKind (componentWord component rim.word j) :=
  P.state ≫ P.close ≫ (tensorWordRelabel capKind Sum.inr P.cap.contour.exteriorWord).hom ≫
    eqToHom (congrArg (tensorWord rimKind) P.exterior)

/-- The rim state of the assembled caps is natural for the component word. -/
theorem rimState_natural :
    Natural (unit host) (wordPassages rimKind rimPass (componentWord component rim.word j)) P.rimState := by
  rw [rimState,← Category.assoc P.state P.close]
  exact natural_comp P.natural (natural_comp (tensorWordRelabel_natural capKind capPass Sum.inr _)
    (tensorWord_eqToHom_natural rimKind rimPass P.exterior))

end SweptRimNumberedState

variable [Finite V] [Finite E]

/-- Assemble an admitted component from each numbered region.
The same individual states, including closed scalar components,
retain their placement property in the assembled tensor. -/
theorem SweptSharedComponentRim.exists_assembledNumberedStates_of_schedule_with
    {n : ℕ} (schedule : ComponentBlockSchedule component rim.word n)
    (edgeNumber : E × Bool ↪ ℕ) (portNumber : Port ↪ ℕ)
    (placed : ∀ j, SweptRimNumberedState (host := host) (pass := pass) rim pairings edgeNumber portNumber j → Prop)
    (pieces : ∀ j ∈ D.sweptActiveComponents W,
      ∃ piece : SweptRimNumberedState (host := host) (pass := pass) rim pairings edgeNumber portNumber j, placed j piece) :
    let selected := D.sweptActiveComponents W
    let closed := closedComponentLabels component rim.word selected
    ∃ (state : ∀ j, 𝟙_ C ⟶ tensorWord rimKind (componentWord component rim.word j))
      (inserted : 𝟙_ C ⟶ tensorWord rimKind rim.word),
      (∀ j ∈ selected, ∃ piece : SweptRimNumberedState (host := host) (pass := pass) rim pairings edgeNumber portNumber j,
        state j = piece.rimState ∧ placed j piece) ∧
      ComponentInsertion rimKind component rim.word state rim.word n inserted ∧
      closed.length + n = selected.card ∧
      Natural (unit host) (wordPassages rimKind rimPass rim.word)
        (scalarWord (componentScalar rimKind component rim.word state) closed ≫ inserted) := by
  classical
  dsimp only
  have covers : (rim.word.map component).toFinset ⊆ D.sweptActiveComponents W := by
    intro j onRim
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp onRim)
    exact cutComponent_active p
  have localState (j : D.SweptRegionLabel W) :
      ∃ state : 𝟙_ C ⟶ tensorWord rimKind (componentWord component rim.word j),
        Natural (unit host) (wordPassages rimKind rimPass (componentWord component rim.word j)) state ∧
        (j ∈ D.sweptActiveComponents W →
          ∃ piece : SweptRimNumberedState (host := host) (pass := pass) rim pairings edgeNumber portNumber j, state = piece.rimState ∧ placed j piece) := by
    by_cases live : j ∈ D.sweptActiveComponents W
    · obtain ⟨P,qualified⟩ := pieces j live
      exact ⟨P.rimState,P.rimState_natural,fun _ => ⟨P,rfl,qualified⟩⟩
    · have absent : j ∉ (rim.word.map component).toFinset := fun here => live (covers here)
      have boundary : [] = componentWord component rim.word j := (componentWord_eq_nil_of_not_mem absent).symm
      exact ⟨eqToHom (congrArg (tensorWord rimKind) boundary),tensorWord_eqToHom_natural rimKind rimPass boundary,
        fun here => (live here).elim⟩
  choose state square chosen using localState
  obtain ⟨inserted,build,count,natural⟩ := exists_fullComponentInsertion_of_schedule rimKind rimPass component
    schedule (D.sweptActiveComponents W) covers state square
  exact ⟨state,inserted,chosen,build,count,natural⟩

end PlanarHom.MultiGraph.PlaneDrawing
