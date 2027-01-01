module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3Device

/-!
# The literal two-terminal cap of an XZZ four-corner block

Figure 2 joins each same-track pair of exposed corners (left top to
right top, and left bottom to right bottom) to a new cubic hub and
leaves one degree-one terminal at each hub. The terminal is identified
with one endpoint of an edge in the doubled host graph. This file
records the graph and its exact finite cover sum; plane rotations are
handled separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph

noncomputable section

/-- The internal vertices of the cap: the block's corners and internal vertices and two hubs. -/
abbrev XZZCapInternal (I : Type*) := (((Bool × Fin 2) ⊕ I) ⊕ Bool)
/-- The edges of the cap: the block's edges, corner edges and hub edges. -/
abbrev XZZCapEdges (F : Type*) := F ⊕ ((Bool × Fin 2) ⊕ Bool)

/-- Original block vertices and edges are retained. The four spoke
edges join a corner to the corresponding hub; the two leaf edges join
each external terminal to its hub. -/
def xzzFourCap {I F : Type*} (block : XZZFourBlock I F) :
    MultiGraph (Bool ⊕ XZZCapInternal I) (XZZCapEdges F) where
  src
    | .inl edge => .inr (.inl (block.src edge))
    | .inr (.inl pair) => .inr (.inl (.inl pair))
    | .inr (.inr side) => .inl side
  dst
    | .inl edge => .inr (.inl (block.dst edge))
    | .inr (.inl pair) => .inr (.inr (pair.2 = 1))
    | .inr (.inr side) => .inr (.inr side)

/-- The colouring of the cap from its terminal bits, corner bits, inner colouring and hub bits. -/
def xzzFourCapColor {I : Type*} (first second : Bool)
    (corners : Bool × Fin 2 → Bool) (inner : I → Bool)
    (hub : Bool → Bool) : Bool ⊕ XZZCapInternal I → Bool
  | .inl false => first
  | .inl true => second
  | .inr (.inl (.inl pair)) => corners pair
  | .inr (.inl (.inr i)) => inner i
  | .inr (.inr side) => hub side

/-- The hub bits allowed by the terminal and corner bits. -/
def XzzFourCapHubAllowed (first second : Bool)
    (corners : Bool × Fin 2 → Bool) (hub : Bool → Bool) : Prop :=
  (∀ pair : Bool × Fin 2,
    corners pair = true ∨ hub (pair.2 = 1) = true) ∧
  (first = true ∨ hub false = true) ∧
  (second = true ∨ hub true = true)

/-- The number of internal colourings making the cap a cover with the given terminal bits. -/
def xzzFourCapCoverCount {I F : Type*}
    (block : XZZFourBlock I F) (first second : Bool) : ℕ :=
  Nat.card {internal : XZZCapInternal I → Bool //
    XzzGraphCover (xzzFourCap block)
      (xzzTwoTerminalColor first second internal)}

private theorem xzzFourCapColor_old {I : Type*}
    (first second : Bool) (corners : Bool × Fin 2 → Bool)
    (inner : I → Bool) (hub : Bool → Bool)
    (vertex : (Bool × Fin 2) ⊕ I) :
    xzzFourCapColor first second corners inner hub (.inr (.inl vertex)) =
      xzzFourColor (fun port => corners (false, port))
        (fun port => corners (true, port)) inner vertex := by
  cases vertex with
  | inl pair =>
      rcases pair with ⟨side, port⟩
      cases side <;> rfl
  | inr i => rfl

theorem xzzFourCapColor_split {I : Type*}
    (first second : Bool) (internal : XZZCapInternal I → Bool) :
    xzzFourCapColor first second
        (fun pair => internal (.inl (.inl pair)))
        (fun i => internal (.inl (.inr i)))
        (fun side => internal (.inr side)) =
      xzzTwoTerminalColor first second internal := by
  funext vertex
  cases vertex with
  | inl side => cases side <;> rfl
  | inr part =>
      cases part with
      | inl old => cases old <;> rfl
      | inr side => rfl

/-- A colouring of the capped block is a cover exactly when its restriction covers the block and
    the cap constraints hold. -/
theorem xzzFourCap_cover_iff {I F : Type*}
    (block : XZZFourBlock I F) (first second : Bool)
    (corners : Bool × Fin 2 → Bool) (inner : I → Bool)
    (hub : Bool → Bool) :
    XzzGraphCover (xzzFourCap block)
      (xzzFourCapColor first second corners inner hub) ↔
      XzzFourCover block (fun port => corners (false, port))
        (fun port => corners (true, port)) inner ∧
      XzzFourCapHubAllowed first second corners hub := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro edge
      simpa only [XzzGraphCover, XzzFourCover, xzzFourCap,
        xzzFourCapColor_old] using h (.inl edge)
    · intro pair
      simpa only [XzzGraphCover, xzzFourCap,
        xzzFourCapColor] using h (.inr (.inl pair))
    · simpa only [XzzGraphCover, xzzFourCap,
        xzzFourCapColor] using h (.inr (.inr false))
    · simpa only [XzzGraphCover, xzzFourCap,
        xzzFourCapColor] using h (.inr (.inr true))
  · rintro ⟨hblock, hspoke, hfirst, hsecond⟩ edge
    rcases edge with (edge | pair | side)
    · simpa only [XzzGraphCover, XzzFourCover, xzzFourCap,
        xzzFourCapColor_old] using hblock edge
    · simpa only [xzzFourCap, xzzFourCapColor] using hspoke pair
    · cases side
      · simpa only [xzzFourCap, xzzFourCapColor] using hfirst
      · simpa only [xzzFourCap, xzzFourCapColor] using hsecond

/-- A cap assignment splits uniquely into corner, old internal, and
hub bits. The old internal and hub choices have independent predicates
once the four corners are fixed. -/
noncomputable def xzzFourCapCoverEquiv {I F : Type*}
    (block : XZZFourBlock I F) (first second : Bool) :
    {internal : XZZCapInternal I → Bool //
      XzzGraphCover (xzzFourCap block)
        (xzzTwoTerminalColor first second internal)} ≃
    Σ corners : Bool × Fin 2 → Bool,
      {inner : I → Bool //
        XzzFourCover block (fun port => corners (false, port))
          (fun port => corners (true, port)) inner} ×
      {hub : Bool → Bool //
        XzzFourCapHubAllowed first second corners hub} := by
  classical
  let combine (corners : Bool × Fin 2 → Bool) (inner : I → Bool)
      (hub : Bool → Bool) : XZZCapInternal I → Bool
    | .inl (.inl pair) => corners pair
    | .inl (.inr i) => inner i
    | .inr side => hub side
  refine
    { toFun := fun chosen =>
        let corners := fun pair => chosen.1 (.inl (.inl pair))
        let inner := fun i => chosen.1 (.inl (.inr i))
        let hub := fun side => chosen.1 (.inr side)
        ⟨corners,
          ⟨⟨inner, ?_⟩, ⟨hub, ?_⟩⟩⟩
      invFun := fun selected =>
        ⟨combine selected.1 selected.2.1.1 selected.2.2.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := (xzzFourCap_cover_iff block first second
        (fun pair => chosen.1 (.inl (.inl pair)))
        (fun i => chosen.1 (.inl (.inr i)))
        (fun side => chosen.1 (.inr side))).mp
      (by simpa only [xzzFourCapColor_split] using chosen.2)
    exact h.1
  · have h := (xzzFourCap_cover_iff block first second
        (fun pair => chosen.1 (.inl (.inl pair)))
        (fun i => chosen.1 (.inl (.inr i)))
        (fun side => chosen.1 (.inr side))).mp
      (by simpa only [xzzFourCapColor_split] using chosen.2)
    exact h.2
  · have h := (xzzFourCap_cover_iff block first second
      selected.1 selected.2.1.1 selected.2.2.1).mpr
      ⟨selected.2.1.2, selected.2.2.2⟩
    have hcolor :
        xzzTwoTerminalColor first second
            (combine selected.1 selected.2.1.1 selected.2.2.1) =
          xzzFourCapColor first second
            selected.1 selected.2.1.1 selected.2.2.1 := by
      funext vertex
      cases vertex with
      | inl side => cases side <;> rfl
      | inr part =>
          cases part with
          | inl old => cases old <;> rfl
          | inr side => rfl
    rw [hcolor]
    exact h
  · intro chosen
    apply Subtype.ext
    funext vertex
    cases vertex with
    | inl old =>
        cases old <;> rfl
    | inr side => rfl
  · rintro ⟨corners, ⟨inner, hub⟩⟩
    rfl

/-- The exact paper two-terminal table is a finite contraction of
the four-corner table with two local hub-choice counts. -/
theorem xzzFourCapCoverCount_eq_sum {I F : Type*} [Fintype I]
    (block : XZZFourBlock I F) (first second : Bool) :
    xzzFourCapCoverCount block first second =
      ∑ corners : Bool × Fin 2 → Bool,
        xzzFourCoverCount block
          (fun port => corners (false, port))
          (fun port => corners (true, port)) *
        Nat.card {hub : Bool → Bool //
          XzzFourCapHubAllowed first second corners hub} := by
  classical
  unfold xzzFourCapCoverCount
  rw [Nat.card_congr (xzzFourCapCoverEquiv block first second)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.card_prod, xzzFourCoverCount]

/-- The hub can be omitted exactly when the endpoint and both adjacent
corners are selected. Thus each side contributes either one or two
hub assignments, independently. -/
def xzzFourCapSideWeight (terminal firstCorner secondCorner : Bool) : ℕ :=
  if terminal && firstCorner && secondCorner then 2 else 1

/-- The number of allowed hub selections is the cap side weight. -/
theorem xzzFourCapHubCount_eq_weight (first second : Bool)
    (corners : Bool × Fin 2 → Bool) :
    Nat.card {hub : Bool → Bool //
      XzzFourCapHubAllowed first second corners hub} =
      xzzFourCapSideWeight first (corners (false, 0))
        (corners (true, 0)) *
      xzzFourCapSideWeight second (corners (false, 1))
        (corners (true, 1)) := by
  classical
  have hallowed (hub : Bool → Bool) :
      XzzFourCapHubAllowed first second corners hub ↔
      (corners (false, 0) = true ∨ hub false = true) ∧
      (corners (true, 0) = true ∨ hub false = true) ∧
      (corners (false, 1) = true ∨ hub true = true) ∧
      (corners (true, 1) = true ∨ hub true = true) ∧
      (first = true ∨ hub false = true) ∧
      (second = true ∨ hub true = true) := by
    constructor
    · rintro ⟨hspokes, hfirst, hsecond⟩
      exact ⟨hspokes (false, 0), hspokes (true, 0),
        hspokes (false, 1), hspokes (true, 1), hfirst, hsecond⟩
    · rintro ⟨h00, h01, h10, h11, hfirst, hsecond⟩
      refine ⟨?_, hfirst, hsecond⟩
      rintro ⟨side, port⟩
      cases side <;> fin_cases port <;> assumption
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hallowed]
  cases first <;> cases second <;>
    cases h00 : corners (false, 0) <;>
    cases h01 : corners (false, 1) <;>
    cases h10 : corners (true, 0) <;>
    cases h11 : corners (true, 1) <;>
    simp [xzzFourCapSideWeight] <;>
    decide +kernel

/-- Two-terminal cover table expressed solely through the four-port
table and the explicit 1-or-2 hub weights. -/
theorem xzzFourCapCoverCount_eq_tableSum {I F : Type*} [Fintype I]
    (block : XZZFourBlock I F) (first second : Bool) :
    xzzFourCapCoverCount block first second =
      ∑ corners : Bool × Fin 2 → Bool,
        xzzFourCoverCount block
          (fun port => corners (false, port))
          (fun port => corners (true, port)) *
        (xzzFourCapSideWeight first (corners (false, 0))
          (corners (true, 0)) *
         xzzFourCapSideWeight second (corners (false, 1))
          (corners (true, 1))) := by
  rw [xzzFourCapCoverCount_eq_sum]
  apply Finset.sum_congr rfl
  intro corners _
  rw [xzzFourCapHubCount_eq_weight]

/-- Split four corner bits into the paper's left and right ordered
two-bit boundary states. -/
def xzzFourCornersEquiv :
    (Bool × Fin 2 → Bool) ≃ XZZFourBoundaryState where
  toFun corners :=
    ((fun port => corners (false, port)),
      (fun port => corners (true, port)))
  invFun state := fun pair =>
    if pair.1 then state.2 pair.2 else state.1 pair.2
  left_inv := by
    intro corners
    funext pair
    rcases pair with ⟨side, port⟩
    cases side <;> rfl
  right_inv := by
    rintro ⟨left, right⟩
    apply Prod.ext <;> funext port
    · rfl
    · rfl

/-- The weight of a boundary state in the cap. -/
def xzzFourCapWeightMatrix (first second : Bool)
    (state : XZZFourBoundaryState) : ℕ :=
  xzzFourCapSideWeight first (state.1 0) (state.2 0) *
    xzzFourCapSideWeight second (state.1 1) (state.2 1)

/-- Literal capped-block endpoint values as a linear functional on
the four-corner transfer vector. -/
theorem xzzFourCapCoverCount_eq_matrixSum {I F : Type*} [Fintype I]
    (block : XZZFourBlock I F) (first second : Bool) :
    xzzFourCapCoverCount block first second =
      ∑ state : XZZFourBoundaryState,
        xzzFourBoundaryVector block state *
          xzzFourCapWeightMatrix first second state := by
  rw [xzzFourCapCoverCount_eq_tableSum]
  exact Finset.sum_equiv xzzFourCornersEquiv
    (by intro corners; simp)
    (by intro corners _; rfl)

end

end SymPlGH.Bridge
