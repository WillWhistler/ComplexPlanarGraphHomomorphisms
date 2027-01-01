module

public import SymPlGH.Statement.PlanarCountingCore

/-!
# Two-sorted planar bipartite graph homomorphisms

The left and right shore counts include isolated vertices. Every edge
occurrence runs from a left vertex to a right vertex, and the block table is
read in that order. A finite fixed palette of unary fields may be placed any
number of times at each vertex. These are the exact values of `T(B)` and `PlBipGH(K; Φ₁, Φ₂)`. No reduction between
this language and a symmetric single-matrix problem is asserted here.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement

/-- Explicit shore counts and ordered cross-shore edge occurrences. -/
structure GraphCode where
  leftVertices : ℕ
  rightVertices : ℕ
  edges : List (ℕ × ℕ)

/-- A two-sorted graph code is valid when every edge joins a left vertex to a right vertex in
    range. -/
def GraphCode.Valid (g : GraphCode) : Prop :=
  ∀ e : Fin g.edges.length,
    (g.edges.get e).1 < g.leftVertices ∧
      (g.edges.get e).2 < g.rightVertices

/-- The typed cross-shore multigraph. Distinct list entries stay distinct,
including parallel edges. -/
def GraphCode.toGraph (g : GraphCode) (h : g.Valid) :
    MultiGraph (Fin g.leftVertices ⊕ Fin g.rightVertices)
      (Fin g.edges.length) where
  src e := Sum.inl ⟨(g.edges.get e).1, (h e).1⟩
  dst e := Sum.inr ⟨(g.edges.get e).2, (h e).2⟩

/-- The actual plane promise; the drawing is a proof, not input data. -/
abbrev PlaneInput :=
  {g : GraphCode // ∃ h : g.Valid, (g.toGraph h).IsPlane}

/-- One fixed rectangular block and two finite palettes of unary fields.
The block need not be symmetric or square. -/
structure Presentation (leftColours rightColours : ℕ) where
  field : ExactFieldPresentation
  block : Fin leftColours → Fin rightColours → field.K
  leftFields : List (Fin leftColours → field.K)
  rightFields : List (Fin rightColours → field.K)

/-- Field labels are typed palette indices. Empty lists give `T(B)`;
repetition applies the same field more than once. -/
structure FieldedInput {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours) where
  graph : PlaneInput
  leftMarks : Fin graph.val.leftVertices → List (Fin P.leftFields.length)
  rightMarks : Fin graph.val.rightVertices → List (Fin P.rightFields.length)

/-- The unmarked two-sorted block value `T(B)` on a checked plane graph. -/
noncomputable def bareValue {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : PlaneInput) : P.field.K := by
  classical
  let g := input.val
  let h := Classical.choose input.property
  exact ∑ leftAssignment : Fin g.leftVertices → Fin leftColours,
    ∑ rightAssignment : Fin g.rightVertices → Fin rightColours,
      ∏ e : Fin g.edges.length,
        P.block
          (leftAssignment ⟨(g.edges.get e).1, (h e).1⟩)
          (rightAssignment ⟨(g.edges.get e).2, (h e).2⟩)

/-- The two-sorted block value with freely placed unary fields on both
shores. The product over each mark list retains repetitions. -/
noncomputable def fieldedValue {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) : P.field.K := by
  classical
  let g := input.graph.val
  let h := Classical.choose input.graph.property
  exact ∑ leftAssignment : Fin g.leftVertices → Fin leftColours,
    ∑ rightAssignment : Fin g.rightVertices → Fin rightColours,
      (∏ e : Fin g.edges.length,
        P.block
          (leftAssignment ⟨(g.edges.get e).1, (h e).1⟩)
          (rightAssignment ⟨(g.edges.get e).2, (h e).2⟩)) *
      (∏ v : Fin g.leftVertices,
        ((input.leftMarks v).map
          (fun label => P.leftFields.get label (leftAssignment v))).prod) *
      (∏ v : Fin g.rightVertices,
        ((input.rightMarks v).map
          (fun label => P.rightFields.get label (rightAssignment v))).prod)

/-- A plane input with no marks. -/
def noFieldsInput {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (graph : PlaneInput) : FieldedInput P where
  graph := graph
  leftMarks := fun _ => []
  rightMarks := fun _ => []

/-- The fielded value of a plane input with no fields equals its bare value. -/
theorem fieldedValue_noFields_eq_bareValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (graph : PlaneInput) :
    fieldedValue P (noFieldsInput P graph) = bareValue P graph := by
  classical
  unfold fieldedValue bareValue
  simp only [noFieldsInput, List.map_nil, List.prod_nil,
    Finset.prod_const_one, mul_one]
  apply Finset.sum_congr (by
    ext x
    exact iff_of_true (Finset.mem_univ x) (Finset.mem_univ x))
  intro leftAssignment _
  apply Finset.sum_congr (by
    ext x
    exact iff_of_true (Finset.mem_univ x) (Finset.mem_univ x))
  intro rightAssignment _
  apply Finset.prod_congr rfl
  intro e _
  rfl

/-- The source-paid graph header records both shore sizes in unary; edge
endpoints are ordinary binary natural words. -/
def encodeGraphCode (g : GraphCode) : List Alphabet :=
  encodePair encodeUnaryNat
    (encodePair encodeUnaryNat
      (encodeList (encodePair encodeNat encodeNat)))
    (g.leftVertices, (g.rightVertices, g.edges))

/-- The public word of a plane input. -/
def encodePlaneInput (input : PlaneInput) : List Alphabet :=
  encodeGraphCode input.val

/-- All field marks are serialized as two vertex-indexed lists of lists,
with their typed indices erased to natural labels. -/
def encodeFieldedInput {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) : List Alphabet :=
  encodePair encodePlaneInput
    (encodePair (encodeList (encodeList encodeNat))
      (encodeList (encodeList encodeNat)))
    (input.graph,
      ((List.ofFn (fun v => (input.leftMarks v).map Fin.val)),
       (List.ofFn (fun v => (input.rightMarks v).map Fin.val))))

end SymPlGH.TwoSorted
