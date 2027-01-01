module

public import SymPlGH.Problem.Native.NativePaidSleeveConnectivity

/-!
# Read a typed table across the actual component of one printed port
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.Source SymPlGH.Algorithm.Pfaffian PlanarHom MultiGraph Set
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)

local notation "Graph" => G.input.graph.val.toGraph (Classical.choose G.input.graph.property)
local notation "Colour" => Fin l ⊕ Fin r

/-- The literal old component reaching a named port. -/
def portComponent (a : Fin n) : G.input.graph.val.ClosedSelection (Classical.choose G.input.graph.property) :=
  GraphCode.ClosedSelection.ofReachablePorts (valid := Classical.choose G.input.graph.property)
    (fun _ : Fin 1 => G.ports a)

theorem mem_portComponent (a b : Fin n) :
    G.ports b ∈ (G.portComponent a).vertices ↔
      Relation.EqvGen (EndpointStep (Graph).src (Graph).dst) (G.ports a) (G.ports b) := by
  constructor
  · rintro ⟨_,path⟩
    exact .symm _ _ path
  · intro path
    exact ⟨0,.symm _ _ path⟩

theorem portComponent_self (a : Fin n) : G.ports a ∈ (G.portComponent a).vertices :=
  (G.mem_portComponent a a).mpr (.refl _)

/-- Use the first colours in the selected component and the second
colours at all the remaining old marked vertices. -/
def pinsOnComponent (a : Fin n) (first last : Fin n → Colour) (j : Fin n) : Colour :=
  if G.ports j ∈ (G.portComponent a).vertices then first j else last j

private theorem pinState_eq {V : Type} (ports : Fin n ↪ V) (old new : Fin n → Colour) (v : V)
    (same : ∀ i, ports i = v → old i = new i) : portState ports old v = portState ports new v := by
  unfold portState
  split
  · rename_i present
    exact congrArg some (same _ (Classical.choose_spec present))
  · rfl

/-- Disconnected marked components exchange their boundary colours
independently. All four entries use the original marked input. -/
theorem tensor_mul_eq_pinsOnComponent (a : Fin n) (first last : Fin n → Colour)
    (typedFirst : ∀ j, shoreSide (first j) = word j) (typedLast : ∀ j, shoreSide (last j) = word j) :
    G.tensor first * G.tensor last = G.tensor (G.pinsOnComponent a first last) *
      G.tensor (G.pinsOnComponent a last first) := by
  let component := G.portComponent a
  let left (x : Fin n → Colour) (v : Fin G.input.graph.val.leftVertices) :=
    (portState G.ports x (.inl v)).bind leftState
  let right (x : Fin n → Colour) (v : Fin G.input.graph.val.rightVertices) :=
    (portState G.ports x (.inr v)).bind rightState
  let inside (x : Fin n → Colour) := (G.input.restrictToComponents component).pinnedValue
    (fun v => left x (component.leftNumbering v).val) (fun v => right x (component.rightNumbering v).val)
  let outside (x : Fin n → Colour) := (G.input.restrictToComponents component.complement).pinnedValue
    (fun v => left x (component.complement.leftNumbering v).val)
    (fun v => right x (component.complement.rightNumbering v).val)
  have combine (x y : Fin n → Colour) (typedX : ∀ j, shoreSide (x j) = word j)
      (typedY : ∀ j, shoreSide (y j) = word j) :
      G.tensor (G.pinsOnComponent a x y) = inside x * outside y := by
    let pins := G.pinsOnComponent a x y
    have typed (j : Fin n) : shoreSide (pins j) = word j := by
      change shoreSide (G.pinsOnComponent a x y j) = word j
      unfold pinsOnComponent
      split
      · exact typedX j
      · exact typedY j
    have sameInside (v : ShoreVertices G.input.graph.val) (h : v ∈ component.vertices) :
        portState G.ports pins v = portState G.ports x v := by
      apply pinState_eq
      intro i atPort
      change G.pinsOnComponent a x y i = x i
      exact ite_eq_left (atPort.symm ▸ h)
    have sameOutside (v : ShoreVertices G.input.graph.val) (h : v ∉ component.vertices) :
        portState G.ports pins v = portState G.ports y v := by
      apply pinState_eq
      intro i atPort
      change G.pinsOnComponent a x y i = y i
      exact ite_eq_right (atPort.symm ▸ h)
    change G.tensor pins = _
    rw [tensor,ite_eq_left typed]
    change G.input.pinnedValue (left pins) (right pins) = _
    rw [G.input.pinnedValue_componentProduct component]
    apply congrArg₂ (· * ·)
    · apply congrArg₂ (G.input.restrictToComponents component).pinnedValue
      · exact funext fun v => congrArg (·.bind leftState) (sameInside _ (component.leftNumbering v).property)
      · exact funext fun v => congrArg (·.bind rightState) (sameInside _ (component.rightNumbering v).property)
    · apply congrArg₂ (G.input.restrictToComponents component.complement).pinnedValue
      · exact funext fun v => congrArg (·.bind leftState) (sameOutside _
          (component.complement.leftNumbering v).property)
      · exact funext fun v => congrArg (·.bind rightState) (sameOutside _
          (component.complement.rightNumbering v).property)
  have self (x : Fin n → Colour) : G.pinsOnComponent a x x = x := by
    funext i
    exact ite_self _
  have firstRead := combine first first typedFirst typedFirst
  have lastRead := combine last last typedLast typedLast
  rw [self] at firstRead lastRead
  rw [firstRead,lastRead,combine first last typedFirst typedLast,combine last first typedLast typedFirst]
  ac_rfl

/-- A nonzero two-by-two minor forces the two marked vertices
to be joined in the actual graph. -/
theorem ports_connected_of_minor {pattern : Fin 2 → Bool} (cap : ResidueBoundaryGadget R pattern)
    (x x' y y' : Colour)
    (xSide : shoreSide x = pattern 0) (x'Side : shoreSide x' = pattern 0)
    (ySide : shoreSide y = pattern 1) (y'Side : shoreSide y' = pattern 1)
    (minor : cap.tensor ![x,y] * cap.tensor ![x',y'] ≠
      cap.tensor ![x,y'] * cap.tensor ![x',y]) :
    let graph := cap.input.graph.val.toGraph (Classical.choose cap.input.graph.property)
    Relation.EqvGen (EndpointStep graph.src graph.dst) (cap.ports 0) (cap.ports 1) := by
  apply (cap.mem_portComponent 0 1).mp
  by_contra off
  have exchange (u v w z : Colour) :
      cap.pinsOnComponent 0 ![u,v] ![w,z] = ![u,z] := by
    funext j
    fin_cases j
    · change (if cap.ports 0 ∈ (cap.portComponent 0).vertices then u else w) = u
      exact ite_eq_left (cap.portComponent_self 0)
    · change (if cap.ports 1 ∈ (cap.portComponent 0).vertices then v else z) = z
      exact ite_eq_right off
  have main : ∀ j, shoreSide (![x,y] j) = pattern j := by
    intro j
    fin_cases j
    · exact xSide
    · exact ySide
  have other : ∀ j, shoreSide (![x',y'] j) = pattern j := by
    intro j
    fin_cases j
    · exact x'Side
    · exact y'Side
  have equality := cap.tensor_mul_eq_pinsOnComponent 0 ![x,y] ![x',y'] main other
  rw [exchange,exchange] at equality
  exact minor equality

end SymPlGH.TwoSorted.ResidueBoundaryGadget
