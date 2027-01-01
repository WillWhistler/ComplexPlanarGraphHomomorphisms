module

public import SymPlGH.Paper.Section14RecordMoveClearVertex

/-!
# The place of the clearing of a vertex (Theorem 14.10, Lemma 14.11, Lemma 14.23)

What the invariants of the record after `Record.clearVertex r x` use of the place of the clearing (`ClearSpot`): the
vertex record of the dart `x` (its root dart `ρ` and its tree `t`, with `n` sectors), the dart code around it, and
the entries of the darts whose sectors are white corners of the vertex: they read the items of the tree in that
corner, after the items of the stretch on their edge (the readings read the trees).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The vertex record of the vertex that holds the dart `x` (the dead record off the list). -/
def Record.hubRec (r : Record) (x : ℕ) : ℕ × RTree := r.vertexTrees.getD (r.hubIndex x) (0, .equality .nil)

/-- The root dart of the vertex that holds `x`. -/
def Record.hubRoot (r : Record) (x : ℕ) : ℕ := (r.hubRec x).1

/-- The tree of the vertex that holds `x`. -/
def Record.hubTree (r : Record) (x : ℕ) : RTree := (r.hubRec x).2

/-- The sectors of the tree of the vertex that holds `x`, seen from its root. -/
def Record.hubSecs (r : Record) (x : ℕ) : List (List CTok) := splitCorners (r.hubTree x).toks

/-- **The place of the clearing of the vertex of the black corner `x`**: a vertex record holds `x`; `R` is an
involution of the darts; the edge of `x` lies on a shaded face; the tree of the vertex is in normal form or the dead
equality tensor; the rotation `L⁻¹` runs round the vertex from the root `ρ` through `2n` distinct darts for the `n`
sectors of the tree, the black corners at the even powers and the white corners at the odd powers; the corner leaves
of the tree, in contour order, are those of the black corners after the root, and are distinct; `x` is a black corner
of the vertex; the entry of every dart of a face whose sector is the white corner `j` of the vertex reads, after the
items of the stretch on its edge, the items of the tree in the sector `j`; the dart before `x` in its face has its
sector at the white corner `L⁻¹ x` just after `x`; and every white corner of the vertex is the sector of a dart of a
face. -/
structure ClearSpot (r : Record) (x : ℕ) : Prop where
  hub_lt : r.hubIndex x < r.vertexTrees.length
  R_inv : ∀ i < r.graph.count, r.graph.R i < r.graph.count ∧ r.graph.R (r.graph.R i) = i
  x_lt : x < r.graph.count
  shaded_Rx : r.graph.shaded.getD (r.graph.R x) false = true
  hubNormal : (r.hubTree x).VertexNormal
  orbit : ∀ k, r.graph.Linv^[k + 2 * (r.hubSecs x).length] (r.hubRoot x) = r.graph.Linv^[k] (r.hubRoot x)
  orbit_inj : ∀ k₁ < 2 * (r.hubSecs x).length, ∀ k₂ < 2 * (r.hubSecs x).length,
    r.graph.Linv^[k₁] (r.hubRoot x) = r.graph.Linv^[k₂] (r.hubRoot x) → k₁ = k₂
  corners : (r.hubTree x).cornerNames =
    (List.range ((r.hubSecs x).length - 1)).map fun k => r.graph.cname (r.graph.Linv^[2 * k + 2] (r.hubRoot x))
  cornersNodup : (r.hubTree x).cornerNames.Nodup
  x_at : ∃ m < (r.hubSecs x).length, x = r.graph.Linv^[2 * m] (r.hubRoot x)
  entries : ∀ f ∈ r.faces, ∀ p ∈ faceSlots f, ∀ j,
    r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R p.1.2) = some j →
      p.2.drop (r.stretchItems (r.graph.R p.1.1)).length = secItems ((r.hubSecs x).getD j [])
  graftSlot : ∀ f ∈ r.faces, ∀ p ∈ faceSlots f, p.1.1 = x → r.graph.R p.1.2 = r.graph.Linv x
  sectorsRead : ∀ j < (r.hubSecs x).length, ∃ f ∈ r.faces, ∃ p ∈ faceSlots f,
    r.graph.sectorOf (r.hubRoot x) (r.hubSecs x).length (r.graph.R p.1.2) = some j

end SymPlGH.Paper.Section14Record
