module

public import SymPlGH.Even.Direct.State
public import SymPlGH.Source.CombinatorialComponents

/-!
# The combinatorial map of a macro drawing and its nesting record

Lemma 14.23, and Lemma 14.34 with
Lemma 13.23 (the hierarchy of the record reads a plane drawing).

* `Macro.toMap`: the rotation system of a drawing. Its darts are the ports of the nodes, in
  node order; the rotation at a node is the cyclic order of its ports; the edge involution
  joins the two ports of a ribbon. A well-formed drawing gives a well-formed map.
* `NestingEntry`, `Macro.NestingRecord`: for every connected component (named by its least
  dart), the enclosing component and the face of it (named by a dart of the face) in which
  the component lies, or `none` for the outer components; the enclosure is well founded.
* `Macro.IsPlaneDrawing`: every component has genus zero and the nesting record is valid.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source

/-- The ribbon names at the ports, in node order: dart `d` is the `d`-th port. -/
def Macro.portNames (m : Macro) : List ℕ := m.2.2.flatMap fun v => v.2.map Prod.fst

/-- The rotation successors of the ports, in node order: the port `k` of a node with `len`
ports, at offset `o`, goes to `o + (k+1) mod len`. -/
def rotationTable : ℕ → List MacroVertex → List ℕ
  | _, [] => []
  | o, v :: vs => (List.range v.2.length).map (fun k => o + (k+1) % v.2.length) ++
      rotationTable (o + v.2.length) vs

/-- Read a number as a dart, falling back to the given dart off the range. -/
def toDart {N : ℕ} (x : ℕ) (d : Fin N) : Fin N := if h : x < N then ⟨x,h⟩ else d

/-- The other port of the ribbon at a port (the port itself if there is none). -/
def otherPort (names : List ℕ) (d : ℕ) : ℕ :=
  ((List.range names.length).find? fun j => decide (j ≠ d ∧ names.getD j 0 = names.getD d 0)).getD d

/-- **The combinatorial map of a drawing** (Lemma 14.23): darts are ports, the rotation is the port
order at each node, the pairing joins the two ports of each ribbon. -/
def Macro.toMap (m : Macro) : MapCode where
  dartCount := m.portNames.length
  rotation d := toDart ((rotationTable 0 m.2.2).getD d.val 0) d
  pairing d := toDart (otherPort m.portNames d.val) d

/-- **The nesting record is valid** (Lemma 14.23): it lists every component of the map once by its
least dart, in a fixed order; an enclosing component is another component, the face dart is a
dart of the enclosing component, and the enclosure is well founded (a depth that drops from a
component to its encloser). -/
structure Macro.NestingRecord (m : Macro) (nesting : List NestingEntry) : Prop where
  listed : (nesting.map Prod.fst).Nodup ∧
    ∀ c : Fin m.toMap.dartCount, m.toMap.IsComponentMinimum c ↔ c.val ∈ nesting.map Prod.fst
  enclosing : ∀ e ∈ nesting, ∀ c f, e.2 = some (c,f) →
    c ∈ nesting.map Prod.fst ∧ c ≠ e.1 ∧ ∃ (hc : c < m.toMap.dartCount) (hf : f < m.toMap.dartCount),
      (⟨f,hf⟩ : Fin m.toMap.dartCount) ∈ m.toMap.reachableFrom ⟨c,hc⟩
  depth : ∃ rank : ℕ → ℕ, ∀ e ∈ nesting, ∀ c f, e.2 = some (c,f) → rank c < rank e.1

/-- **A plane drawing** (for Lemma 14.13): every component of its map has genus zero, and the
nesting record places the components in faces of one another. -/
structure Macro.IsPlaneDrawing (m : Macro) (nesting : List NestingEntry) : Prop where
  planar : m.toMap.IsPlanar
  nested : m.NestingRecord nesting

end SymPlGH.Record.Direct
