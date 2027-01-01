module

public import SymPlGH.Structure.Primary.FieldNetwork

/-!
# The palette network of a field network

Lemma 10.3. From a field network and a presentation: the old vertices
become columns, the midpoints rows carrying a mark word, every half-edge a bundle from its
midpoint to its old vertex, and every corner link a path between two midpoints through a
middle column. The exponents of the bundles and of the paths are parameters; their choice
(residues of the text) is made with the legality.

* `FieldNetwork.linkNetwork`: the network data.
* `FieldNetwork.linkSublistRows`: its plane certificate, the rows of the graph with the
  corner links (`FieldNetwork.linkRows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open scoped BigOperators

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n) {l r : ℕ} (P : Presentation l r)

/-- The edges of the graph with the corner links away from the apex. -/
abbrev LinkEdge := {e : (Fin n ⊕ N.H) ⊕ N.centres.Spoke //
  N.linkGraph.src e ≠ none ∧ N.linkGraph.dst e ≠ none}

/-- Old vertices are columns, midpoints rows. -/
def linkSide : Fin n ⊕ (N.V ⊕ N.M) → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun _ => true) (fun _ => false))

/-- Link edges from midpoints start on side false. -/
theorem linkSide_src (e : N.LinkEdge) (hs : ∃ μ, N.linkGraph.src e.val = some (.inr (.inr μ))) :
    N.linkSide (SymPlGH.ApexCut.unwrap e.property.1) = false := by
  obtain ⟨μ, hμ⟩ := hs
  have key : SymPlGH.ApexCut.unwrap e.property.1 = .inr (.inr μ) :=
    Option.some_injective _ ((SymPlGH.ApexCut.some_unwrap e.property.1).trans hμ)
  rw [key]
  rfl

/-- Link edges to midpoints end on side false. -/
theorem linkSide_dst (e : N.LinkEdge) (hs : ∃ μ, N.linkGraph.dst e.val = some (.inr (.inr μ))) :
    N.linkSide (SymPlGH.ApexCut.unwrap e.property.2) = false := by
  obtain ⟨μ, hμ⟩ := hs
  have key : SymPlGH.ApexCut.unwrap e.property.2 = .inr (.inr μ) :=
    Option.some_injective _ ((SymPlGH.ApexCut.some_unwrap e.property.2).trans hμ)
  rw [key]
  rfl

/-- The kind of a link-graph edge: a bundle of `bexp` edges on a half-edge, a path with
exponents `cexp` on a corner link. -/
def linkKind (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ) (e : N.LinkEdge) : EdgeKind :=
  match e.val with
  | .inl (.inl _) => .direct 0
  | .inl (.inr h) => .direct (bexp h)
  | .inr a => .path (cexp a).1 (cexp a).2

/-- The kind of a link edge determines its sides. -/
theorem linkKind_sides (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ) (e : N.LinkEdge) :
    match N.linkKind bexp cexp e with
    | .direct _ => N.linkSide (SymPlGH.ApexCut.unwrap e.property.1) = false ∧
        N.linkSide (SymPlGH.ApexCut.unwrap e.property.2) = true
    | .path _ _ => N.linkSide (SymPlGH.ApexCut.unwrap e.property.1) =
        N.linkSide (SymPlGH.ApexCut.unwrap e.property.2) := by
  obtain ⟨e, hsrc, hdst⟩ := e
  rcases e with (i | p) | a
  · exact absurd rfl hsrc
  · refine ⟨N.linkSide_src ⟨_, hsrc, hdst⟩ ⟨N.mid p, rfl⟩, ?_⟩
    have key : SymPlGH.ApexCut.unwrap hdst = halfDst N.old p :=
      Option.some_injective _ (SymPlGH.ApexCut.some_unwrap hdst)
    rw [key]
    unfold halfDst oldVertex
    rcases N.old p with i | v <;> rfl
  · change N.linkSide _ = N.linkSide _
    rw [N.linkSide_src ⟨_, hsrc, hdst⟩ (N.link_src a hsrc), N.linkSide_dst ⟨_, hsrc, hdst⟩ (N.link_dst a hdst)]

/-- Link edges of a field network have decidable equality. -/
instance instLinkEdgeDecidableEq : DecidableEq N.LinkEdge := fun _ _ => Classical.propDecidable _

/-- **The palette network of a field network** (Section 10). -/
abbrev linkNetwork (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) : PlaneNetwork P n where
  V := N.V ⊕ N.M
  E := N.LinkEdge
  src e := SymPlGH.ApexCut.unwrap e.property.1
  dst e := SymPlGH.ApexCut.unwrap e.property.2
  side := N.linkSide
  kind := N.linkKind bexp cexp
  kindSides := N.linkKind_sides bexp cexp
  marks
    | .inl _ => []
    | .inr μ => mark μ

variable (nPos : 0 < n) (degree : ∀ v : N.V, ∃ h : N.H, N.old h = .inr v)
  (midDegree : ∀ μ : N.M, ∃ h : N.H, N.mid h = μ)

/-- The plane certificate of the palette network: the rows of the graph with the corner
links, with the ports in order on the apex. -/
def linkSublistRows (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) :
    (N.linkNetwork P bexp cexp mark).SublistRows where
  A := (Fin n ⊕ N.H) ⊕ N.centres.Spoke
  graph := N.linkGraph
  rows := N.linkRows nPos degree midDegree
  plane := N.linkRows_plane nPos degree midDegree
  outerEdge i := .inl (.inl i)
  shift := (N.linkRows_sublist nPos degree midDegree).choose
  sub := (N.linkRows_sublist nPos degree midDegree).choose_spec
  outer_dst _ := rfl
  inner := Equiv.refl _
  innerSrc e := (SymPlGH.ApexCut.some_unwrap e.property.1).symm
  innerDst e := (SymPlGH.ApexCut.some_unwrap e.property.2).symm

end FieldNetwork

end SymPlGH.Structure.Primary
