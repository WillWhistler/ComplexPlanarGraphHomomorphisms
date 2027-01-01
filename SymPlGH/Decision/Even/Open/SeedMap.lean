module

public import SymPlGH.Decision.Even.Open.StateInv

/-!
# The seed map of the open reduction

Lemma 14.21 (the entrance at a fixed colouring; the exterior is coloured white. Even degrees give a face
colouring by parity of dual paths since every edge cut has even size. Orient with black on the left. At degree `2m > 0`
the `m` black corners alternate with the `m` incident edges directed `R → L`), and a terminal has
a white exterior corner between consecutive legs leading from its COPY tree to the black hosts (Theorem 42.1).

**A seed map** (`SeedMap`) is the checkerboard map of a connected gadget with even degrees, the exterior white, on the
darts `SeedDart half`: the `2 · half v` darts of the vertex `v`, numbered in the order of `left⁻¹` from its root
`(v, 0)` (`seedLeft`: `left (v, i) = (v, i - 1)`), with the pairing of the edges, the colours of the faces, the lists of
the black faces, of the inner white faces and of the outer face, and the two ports. Its laws (`SeedMap.Good`): the
records of a state (one record per vertex, rooted at a black corner; the face lists partition the darts into cycles of
the face walk of one colour), every inner white face listed from a dart of a vertex of the shore `L`, and the two ports
distinct vertices of `L` whose top white corners (`SeedMap.topCorner`, the corner before the root corner) lie on the
outer face. A face listed by its darts reads the corners `right w` against the walk (`SeedMap.readCorners`); the outer
region is read from the top corner of the first port (`SeedMap.outerCorners`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

section Darts

variable {V : Type} [Fintype V] [DecidableEq V] (half : V → ℕ)

/-- **The darts of a seed map**: at the vertex `v` the darts `(v, i)`, `i < 2 · half v`, numbered in the order of
`left⁻¹` from the root `(v, 0)`. -/
abbrev SeedDart := Σ v : V, Fin (2 * half v)

/-- **The rotation of a seed map**: `left (v, i) = (v, i - 1)`. -/
def seedLeft : Equiv.Perm (SeedDart half) := Equiv.sigmaCongrRight fun v => (finRotate (2 * half v)).symm

end Darts

/-- **A seed map** (for Theorem 42.1): the checkerboard map of a connected gadget with even degrees, the exterior white,
its darts numbered at every vertex from a root with a black corner, with the lists of its faces and its two ports. -/
structure SeedMap (V : Type) [Fintype V] [DecidableEq V] where
  half : V → ℕ
  half_pos : ∀ v, 1 ≤ half v
  shore : V → Bool
  right : Equiv.Perm (SeedDart half)
  colour : SeedDart half → Bool
  right_invol : Function.Involutive right
  shore_right : ∀ d, shore (right d).1 = !shore d.1
  colour_face : ∀ d, colour ((seedLeft half * right) d) = colour d
  colour_right : ∀ d, colour (right d) = !colour d
  blacks : List (List (SeedDart half))
  whites : List (List (SeedDart half))
  outer : List (SeedDart half)
  port₁ : V
  port₂ : V

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V)

/-- The darts. -/
abbrev D := SeedDart SM.half

/-- The permutation system. -/
def S : PermutationSystem SM.D := ⟨seedLeft SM.half, SM.right⟩

/-- The checkerboard colouring. -/
def C : SM.S.CheckerboardColouring where
  shore d := SM.shore d.1
  faceColour := SM.colour
  pairInvolutive := SM.right_invol
  shoreAtVertex _ := rfl
  shoreAcrossEdge := SM.shore_right
  colourAtFace := SM.colour_face
  colourAcrossEdge := SM.colour_right

/-- The root dart of a vertex. -/
def root (v : V) : SM.D := ⟨v, ⟨0, by have := SM.half_pos v; omega⟩⟩

/-- The darts of a vertex after its root, in the order of `left⁻¹`. -/
def rest (v : V) : List SM.D := (List.finRange (2 * SM.half v)).tail.map fun i => ⟨v, i⟩

/-- The dart `(v, i)`, for `i < 2 · half v`. -/
def dart (v : V) (i : ℕ) (h : i < 2 * SM.half v) : SM.D := ⟨v, ⟨i, h⟩⟩

/-- An injective numbering of the darts. -/
def code (d : SM.D) : ℕ := (Fintype.equivFin SM.D d).val

/-- **The name of the corner of a dart** (distinct from the marks `0` and `1`). -/
def cnm (d : SM.D) : ℕ := SM.code d + 2

/-- **The name of the `j`-th leg at a dart.** -/
def nm (d : SM.D) (j : ℕ) : ℕ := Nat.pair (SM.code d) j


/-- **The corners read by a face** listed in the order of the face walk: `right w` for the darts `w` against the walk,
from the dart before the last. -/
def readCorners (ds : List SM.D) : List SM.D := ((ds.rotate (ds.length - 1)).reverse).map SM.right

/-- The top white corner of a vertex, where its mark sits. -/
def topCorner (v : V) : SM.D := ⟨v, ⟨2 * SM.half v - 1, by have := SM.half_pos v; omega⟩⟩

/-- **The corners read by the outer region from the first mark.** -/
def outerCorners : List SM.D :=
  (SM.readCorners SM.outer).rotate ((SM.readCorners SM.outer).idxOf (SM.topCorner SM.port₁) + 1)

/-- **The laws of a seed map**: its records are those of a state (one record per vertex, the face lists partitioning
the darts into cycles of the face walk of one colour), every inner white face is listed from a dart of a vertex of the
shore `L`, the two ports are distinct vertices of the shore `L` whose top white corners lie on the outer face. -/
structure Good : Prop where
  records : RecInv SM.S SM.C ((Finset.univ.toList : List V).map fun v => (SM.root v, SM.rest v)) SM.blacks SM.whites
    [SM.outer]
  whiteStart : ∀ ds ∈ SM.whites, ∃ w ws, ds = w :: ws ∧ SM.shore w.1 = false
  ports_ne : SM.port₁ ≠ SM.port₂
  port₁_L : SM.shore SM.port₁ = false
  port₂_L : SM.shore SM.port₂ = false
  top₁ : SM.topCorner SM.port₁ ∈ SM.readCorners SM.outer
  top₂ : SM.topCorner SM.port₂ ∈ SM.readCorners SM.outer

end SeedMap

/-- A dart is read as a corner from a list exactly when it is the right neighbour of a member. -/
theorem SeedMap.mem_readCorners_iff {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) (ds : List SM.D)
    (c : SM.D) : c ∈ SM.readCorners ds ↔ ∃ w ∈ ds, SM.right w = c := by
  unfold SeedMap.readCorners
  simp only [List.mem_map, List.mem_reverse, List.mem_rotate]

end SymPlGH.Decision.Even.Open
