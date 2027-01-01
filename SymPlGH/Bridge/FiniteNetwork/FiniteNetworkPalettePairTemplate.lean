module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkPaletteReducedDomainsFinite
public import SymPlGH.Bridge.Challenge.ChallengePaletteBipartite
public import SymPlGH.Core.Finite.FiniteOrderedCupCoboundary
public import Mathlib.Tactic

/-!
# The finite pair template of a fixed bipartite palette

This is the one-sort, ordinary fixed-palette instance of the pair
template `K_P`. A coupon is a signature on one
palette shore. A pair vertex contains two supported local tuples of
that coupon. A leg and one face side determine an ordered triangle;
the two face sides have opposite signs. The three edge families are
local legs, wire-label pairs with a side, and cyclic coupon corners.

The exact support-table certificate ensures that every tuple entry is
a supported physical palette tuple. This file constructs the finite
complex and its incidence only. The map from an instance pair complex
and the cup-criterion implication are separate results.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core
open scoped BigOperators

namespace FiniteNetworkPalettePairTemplate

/-- A real signature on either shore of the public palette. -/
abbrev Coupon {d : ℕ} (P : Presentation d) :=
  Σ side : Bool, Fin (paletteSide P.palette side).length

/-- The side and label of a coupon. -/
def Coupon.sideLabel {d : ℕ} {P : Presentation d}
    (coupon : Coupon P) : Bool × ℕ :=
  (coupon.1, coupon.2.val)

/-- The arity of the signature of a coupon. -/
def Coupon.arity {d : ℕ} {P : Presentation d}
    (coupon : Coupon P) : ℕ :=
  ((paletteSide P.palette coupon.1).get coupon.2).arity

/-- The two physical tuples selected from one coupon's support block. -/
abbrev TuplePair {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :=
  Σ coupon : Coupon P,
    Fin (finiteNetworkPaletteDomainAt tables coupon.sideLabel).length ×
      Fin (finiteNetworkPaletteDomainAt tables coupon.sideLabel).length

/-- One of the two tuples of a tuple pair. -/
def TuplePair.tuple {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains}
    (pair : TuplePair P tables) (second : Bool) : List ℕ :=
  (finiteNetworkPaletteDomainAt tables pair.1.sideLabel).get
    (if second then pair.2.2 else pair.2.1)

private theorem nonzero_arity {d n arity : ℕ}
    (P : Presentation d) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid P.palette arity label)
    (assignment : Fin n → Fin d)
    (hnonzero : closedPaletteSignature P.palette n label assignment ≠ 0) :
    n = arity := by
  obtain ⟨index, hindex, harity⟩ := hvalid
  let side := paletteSide P.palette label.1
  have hbound : label.2 < side.length := by
    rw [← hindex]
    exact index.isLt
  have hget : side.get ⟨label.2, hbound⟩ = side.get index := by
    congr 1
    exact Fin.ext hindex.symm
  by_contra hneq
  have hsig : n ≠ (side.get index).arity := by
    rw [harity]
    exact hneq
  change (if hl : label.2 < side.length then
      let sig := side.get ⟨label.2, hl⟩
      if ha : n = sig.arity then
        sig.table (fun port => assignment (Fin.rev (Fin.cast ha.symm port)))
      else 0 else 0) ≠ 0 at hnonzero
  rw [dite_eq_left hbound, hget, dite_eq_right hsig] at hnonzero
  exact hnonzero rfl

/-- Both entries of a certified tuple pair have the coupon's true arity. -/
theorem tuple_length_eq_arity {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables)
    (pair : TuplePair P tables) (second : Bool) :
    (pair.tuple second).length = pair.1.arity := by
  have hmem : pair.tuple second ∈
      finiteNetworkPaletteDomainAt tables pair.1.sideLabel :=
    List.get_mem _ _
  obtain ⟨⟨assignment, _, hnonzero⟩, _⟩ :=
    (H.tableIff pair.1.sideLabel (pair.tuple second)).mp hmem
  exact nonzero_arity P pair.1.sideLabel
    ⟨pair.1.2, rfl, rfl⟩ assignment hnonzero

/-- The physical label at a coupon-pair leg, typed by the palette
domain. Its value is the literal entry of the certified table. -/
def labelAt {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables)
    (pair : TuplePair P tables) (second : Bool)
    (port : Fin pair.1.arity) : Fin d := by
  let row := pair.tuple second
  let position : Fin row.length :=
    Fin.cast (tuple_length_eq_arity P tables H pair second).symm port
  have hmem : row ∈ finiteNetworkPaletteDomainAt tables pair.1.sideLabel :=
    List.get_mem _ _
  refine ⟨row.get position, ?_⟩
  obtain ⟨⟨assignment, hlist, _⟩, _⟩ :=
    (H.tableIff pair.1.sideLabel row).mp hmem
  have hlabels : ∀ label ∈ row, label < d := by
    intro label hlabel
    rw [hlist] at hlabel
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hlabel
    exact (assignment index).isLt
  exact hlabels _ (List.get_mem _ _)

/-- The label at a port has as value the entry of the chosen tuple at that port. -/
theorem labelAt_val {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables)
    (pair : TuplePair P tables) (second : Bool)
    (port : Fin pair.1.arity) :
    (labelAt P tables H pair second port).val =
      (pair.tuple second).get
        (Fin.cast (tuple_length_eq_arity P tables H pair second).symm port) :=
  rfl

/-- Pair-coupon vertices, wire-label-pair vertices, and the one face
vertex of the palette template. -/
abbrev Vertex {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :=
  TuplePair P tables ⊕ ((Fin d × Fin d) ⊕ Unit)

/-- Leg edges, wire-side edges, and cyclic-corner edges. -/
abbrev Edge {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :=
  (Σ pair : TuplePair P tables, Fin pair.1.arity) ⊕
    (((Fin d × Fin d) × Bool) ⊕
      (Σ pair : TuplePair P tables, Fin pair.1.arity))

/-- For each pair of supported coupon tuples and leg, there are two
signed triangles, one on each face side. -/
abbrev Triangle {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :=
  Σ pair : TuplePair P tables, Fin pair.1.arity × Bool

/-- The physical port order is opposite to the source vertex rotation.
The corner preceding leg `p` is indexed by the next numeric port. -/
def nextCorner {d : ℕ} {P : Presentation d}
    (coupon : Coupon P) (port : Fin coupon.arity) : Fin coupon.arity :=
  finRotate coupon.arity port

/-- The orientation sign agrees with the physical flag convention:
left coupons are positive on the first face side and right coupons
on the second. -/
def sign {d : ℕ} {P : Presentation d}
    {tables : FiniteNetworkPaletteDomains}
    (triangle : Triangle P tables) : ℚ :=
  finiteNetworkFlagSign triangle.1.1.1 triangle.2.2

/-- Exact ordered incidence of the fixed palette pair template.
The wire edge's final bit is its left/right face side. -/
def complex {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (H : FiniteNetworkPaletteDomainsExact P (fun _ _ => True) tables) :
    FiniteOrderedTriangleVertices (Vertex P tables)
      (Edge P tables) (Triangle P tables) where
  edges := {
    edge01 := fun triangle => Sum.inl ⟨triangle.1, triangle.2.1⟩
    edge12 := fun triangle => Sum.inr (Sum.inl
      ((labelAt P tables H triangle.1 false triangle.2.1,
        labelAt P tables H triangle.1 true triangle.2.1),
          triangle.2.2))
    edge02 := fun triangle => Sum.inr (Sum.inr
      ⟨triangle.1, if triangle.1.1.1 = triangle.2.2 then
        triangle.2.1 else nextCorner triangle.1.1 triangle.2.1⟩) }
  source := fun edge => match edge with
    | Sum.inl leg => Sum.inl leg.1
    | Sum.inr (Sum.inl wire) => Sum.inr (Sum.inl wire.1)
    | Sum.inr (Sum.inr corner) => Sum.inl corner.1
  target := fun edge => match edge with
    | Sum.inl leg => Sum.inr (Sum.inl
        (labelAt P tables H leg.1 false leg.2,
          labelAt P tables H leg.1 true leg.2))
    | Sum.inr (Sum.inl _) => Sum.inr (Sum.inr ())
    | Sum.inr (Sum.inr _) => Sum.inr (Sum.inr ())
  vertex0 := fun triangle => Sum.inl triangle.1
  vertex1 := fun triangle => Sum.inr (Sum.inl
    (labelAt P tables H triangle.1 false triangle.2.1,
      labelAt P tables H triangle.1 true triangle.2.1))
  vertex2 := fun _ => Sum.inr (Sum.inr ())
  edge01_source := by intro triangle; rfl
  edge01_target := by intro triangle; rfl
  edge12_source := by intro triangle; rfl
  edge12_target := by intro triangle; rfl
  edge02_source := by intro triangle; rfl
  edge02_target := by intro triangle; rfl

/-- Pair vertices, all ordered wire-label pairs, and one face vertex. -/
theorem card_vertices {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :
    Fintype.card (Vertex P tables) =
      Fintype.card (TuplePair P tables) + d ^ 2 + 1 := by
  classical
  simp [Vertex, Fintype.card_sum, Fintype.card_prod, pow_two]
  omega

/-- The edge count is two local copies of the coupon-pair leg count
plus the two wire sides for every ordered pair of domain labels. -/
theorem card_edges {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains) :
    Fintype.card (Edge P tables) =
      2 * (∑ pair : TuplePair P tables, pair.1.arity) + 2 * d ^ 2 := by
  classical
  simp [Edge, Fintype.card_sigma, Fintype.card_sum,
    Fintype.card_prod, pow_two]
  omega

end FiniteNetworkPalettePairTemplate

end SymPlGH.Bridge
