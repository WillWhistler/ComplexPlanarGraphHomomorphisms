module

public import SymPlGH.Encoding.UnaryNatural
public import SymPlGH.Encoding.Subtype
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Public source for counting bipartite independent sets

Two unary counts declare the left and right shores, including isolated
vertices. An ordered list stores edge occurrences as pairs of binary
indices. The checker requires each endpoint to belong to its shore.
-/

@[expose] public section

namespace SymPlGH.Problem.BipartiteIndependentSet

open scoped BigOperators

/-- Explicit shore counts and ordered edge occurrences. -/
abbrev RawCode := ℕ × (ℕ × List (ℕ × ℕ))

/-- Every stored left and right endpoint must lie in the declared shore. -/
def WellFormed (raw : RawCode) : Prop :=
  ∀ edge ∈ raw.2.2, edge.1 < raw.1 ∧ edge.2 < raw.2.1

/-- A public bipartite graph code with checked endpoints. -/
abbrev Code := {raw : RawCode // WellFormed raw}

/-- The two shore counts are unary, so isolated vertices pay for their
presence in the public word. Edge endpoints use binary naturals. -/
def rawBitEncoding : BitEncoding RawCode :=
  prodBitEncoding unaryNatBitEncoding
    (prodBitEncoding unaryNatBitEncoding
      (listBitEncoding
        (prodBitEncoding natBitEncoding natBitEncoding)))

/-- The checker proof is erased from the physical source word. -/
noncomputable def bitEncoding : BitEncoding Code :=
  BitEncoding.restrict rawBitEncoding WellFormed

/-- The number of left vertices of a source. -/
def leftCount (source : Code) : ℕ := source.val.1

/-- The number of right vertices of a source. -/
def rightCount (source : Code) : ℕ := source.val.2.1

/-- The edge list of a source. -/
def rawEdges (source : Code) : List (ℕ × ℕ) := source.val.2.2

/-- The number of edges of a source. -/
def edgeCount (source : Code) : ℕ := (rawEdges source).length

/-- The checked endpoints of one stored edge occurrence. -/
def edgeAt (source : Code) (index : Fin (edgeCount source)) :
    Fin (leftCount source) × Fin (rightCount source) := by
  let edge := (rawEdges source)[index]
  have hmem : edge ∈ rawEdges source := by
    exact List.getElem_mem index.isLt
  have hvalid := source.property edge hmem
  exact (⟨edge.1, hvalid.1⟩, ⟨edge.2, hvalid.2⟩)

/-- Edge occurrences stay in their original order, including duplicates. -/
def typedEdges (source : Code) :
    List (Fin (leftCount source) × Fin (rightCount source)) :=
  List.ofFn (edgeAt source)

/-- The typed edge list has one entry per edge. -/
@[simp] theorem typedEdges_length (source : Code) :
    (typedEdges source).length = edgeCount source := by
  simp [typedEdges]

/-- Construct a checked public source from an ordered typed edge list. -/
def ofTypedEdges (left right : ℕ)
    (edges : List (Fin left × Fin right)) : Code := by
  refine ⟨(left, (right, edges.map fun edge =>
    (edge.1.val, edge.2.val))), ?_⟩
  intro edge hedge
  obtain ⟨typed, _htyped, rfl⟩ := List.mem_map.mp hedge
  exact ⟨typed.1.isLt, typed.2.isLt⟩

/-- A source built from typed edges on `left` and `right` vertices has left count `left`. -/
@[simp] theorem leftCount_ofTypedEdges (left right : ℕ)
    (edges : List (Fin left × Fin right)) :
    leftCount (ofTypedEdges left right edges) = left := rfl

/-- A source built from typed edges on `left` and `right` vertices has right count `right`. -/
@[simp] theorem rightCount_ofTypedEdges (left right : ℕ)
    (edges : List (Fin left × Fin right)) :
    rightCount (ofTypedEdges left right edges) = right := rfl

/-- Building a source from typed edges and reading them back recovers them. -/
@[simp] theorem typedEdges_ofTypedEdges (left right : ℕ)
    (edges : List (Fin left × Fin right)) :
    typedEdges (ofTypedEdges left right edges) = edges := by
  apply List.ext_getElem
  · change (List.ofFn (edgeAt (ofTypedEdges left right edges))).length =
      edges.length
    rw [List.length_ofFn]
    simp [edgeCount, rawEdges, ofTypedEdges]
  · intro index hleft hright
    dsimp only [typedEdges] at hleft ⊢
    rw [List.getElem_ofFn]
    apply Prod.ext
    · apply Fin.ext
      simp [edgeAt, edgeCount, rawEdges, ofTypedEdges]
      rfl
    · apply Fin.ext
      simp [edgeAt, edgeCount, rawEdges, ofTypedEdges]
      rfl

/-- A pair of Boolean shore assignments represents an independent set
exactly when no stored edge has both endpoints selected. -/
def compatible {left right : ℕ}
    (edges : List (Fin left × Fin right))
    (assignment : (Fin left → Bool) × (Fin right → Bool)) : Prop :=
  ∀ edge ∈ edges,
    ¬ (assignment.1 edge.1 = true ∧ assignment.2 edge.2 = true)

/-- Exact number of independent subsets, with isolated vertices included. -/
noncomputable def count {left right : ℕ}
    (edges : List (Fin left × Fin right)) : ℕ := by
  classical
  exact ∑ assignment : (Fin left → Bool) × (Fin right → Bool),
    if compatible edges assignment then 1 else 0

/-- With no edge occurrences, every assignment is independent. -/
@[simp] theorem count_nil (left right : ℕ) :
    count ([] : List (Fin left × Fin right)) =
      2 ^ (left + right) := by
  classical
  simp [count, compatible, Fintype.card_prod, pow_add]

/-- The value of the checked public source. -/
noncomputable def value (source : Code) : ℕ :=
  count (typedEdges source)

/-- The value of a source built from typed edges is the count of the edge list. -/
@[simp] theorem value_ofTypedEdges (left right : ℕ)
    (edges : List (Fin left × Fin right)) :
    value (ofTypedEdges left right edges) = count edges := by
  simp [value]

end SymPlGH.Problem.BipartiteIndependentSet
