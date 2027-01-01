module

public import SymPlGH.Problem.Native.NativeRailQuery

/-!
# Value of the original marked rail occurrences

The query counts at the numbered rail vertices. Each old edge
still gives one factor, including coincident parallel occurrences.
At each sewn rail vertex the product uses the concatenation of
the old mark lists while an isolated vertex retains its own term.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeRailPlacement

open scoped BigOperators Classical

variable {l r : ℕ} {P : Presentation l r}

/-- Read the interaction on two addresses of the physical placement. -/
def edgeFactor {a b : ℕ} (left : Fin a → Fin l) (right : Fin b → Fin r)
    (edge : ℕ × ℕ) : P.field.K :=
  if h : edge.1 < a then if k : edge.2 < b then P.block (left ⟨edge.1,h⟩) (right ⟨edge.2,k⟩) else 0 else 0

/-- Read one original mark at a vertex colour. -/
def markFactor {C : Type} (fields : List (C → P.field.K)) (x : C) (mark : ℕ) : P.field.K :=
  if h : mark < fields.length then fields.get ⟨mark,h⟩ x else 0

private theorem marks_map_val {C : Type} (fields : List (C → P.field.K)) (x : C)
    (marks : List (Fin fields.length)) :
    (marks.map Fin.val).map (markFactor fields x) = marks.map (fun label => fields.get label x) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro mark _
  exact dite_eq_left mark.isLt

private theorem piece_edge_product {K : Type} [Monoid K] (pieces : List NativeRailPiece) (term : ℕ × ℕ → K) :
    ((pieces.flatMap NativeRailPiece.edgeRows).map term).prod =
      (pieces.map fun piece => (piece.edgeRows.map term).prod).prod := by
  induction pieces with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons,ih]

/-- The closed assignment weight in piece order. The vertex
factors are the gathered words at the actual seam addresses. -/
def assignmentWeight (layout : NativeRailPlacement)
    (left : Fin layout.graph.leftVertices → Fin l) (right : Fin layout.graph.rightVertices → Fin r) : P.field.K :=
  (layout.2.map fun piece => (piece.edgeRows.map (edgeFactor (P := P) left right)).prod).prod *
    (∏ v : Fin layout.graph.leftVertices, ((layout.marksAt false v.val).map (markFactor P.leftFields (left v))).prod) *
    (∏ v : Fin layout.graph.rightVertices, ((layout.marksAt true v.val).map (markFactor P.rightFields (right v))).prod)

/-- The exact sum over physical rail colours of the placed pieces. -/
def assignedValue (layout : NativeRailPlacement) : P.field.K :=
  ∑ left : Fin layout.graph.leftVertices → Fin l, ∑ right : Fin layout.graph.rightVertices → Fin r,
    assignmentWeight (P := P) layout left right

/-- The official base-palette answer is the full physical
contraction of the placed rows. -/
theorem query_value_eq_assignedValue (R : ResiduePalette P) (input : Certified R) :
    residueValue R (query R input) = assignedValue (P := P) input.val := by
  let g := input.val.graph
  let fields := (query R input).val
  let valid : g.Valid := Classical.choose fields.graph.property
  change (∑ left : Fin g.leftVertices → Fin l, ∑ right : Fin g.rightVertices → Fin r,
    (∏ e : Fin g.edges.length, P.block (left ⟨(g.edges.get e).1,(valid e).1⟩) (right ⟨(g.edges.get e).2,(valid e).2⟩)) *
      (∏ v : Fin g.leftVertices, ((fields.leftMarks v).map (fun mark => P.leftFields.get mark (left v))).prod) *
      (∏ v : Fin g.rightVertices, ((fields.rightMarks v).map (fun mark => P.rightFields.get mark (right v))).prod)) = _
  unfold assignedValue
  refine Finset.sum_congr rfl fun left _ => Finset.sum_congr rfl fun right _ => ?_
  have localEdge (e : Fin g.edges.length) :
      P.block (left ⟨(g.edges.get e).1,(valid e).1⟩) (right ⟨(g.edges.get e).2,(valid e).2⟩) =
        edgeFactor (P := P) left right (g.edges.get e) := by
    unfold edgeFactor
    rw [dite_eq_left (valid e).1,dite_eq_left (valid e).2]
  have edges :
      (∏ e : Fin g.edges.length, P.block (left ⟨(g.edges.get e).1,(valid e).1⟩) (right ⟨(g.edges.get e).2,(valid e).2⟩)) =
        (input.val.2.map fun piece => (piece.edgeRows.map (edgeFactor (P := P) left right)).prod).prod := by
    calc
      _ = ∏ e : Fin g.edges.length, edgeFactor (P := P) left right (g.edges.get e) :=
        Finset.prod_congr rfl fun e _ => localEdge e
      _ = _ := by
        rw [← List.prod_ofFn]
        change (List.ofFn fun i : Fin g.edges.length => edgeFactor (P := P) left right g.edges[i.val]).prod = _
        rw [List.ofFn_getElem_eq_map]
        exact piece_edge_product _ _
  have leftRead (v : Fin g.leftVertices) :
      ((fields.leftMarks v).map (fun mark => P.leftFields.get mark (left v))).prod =
        ((input.val.marksAt false v.val).map (markFactor P.leftFields (left v))).prod := by
    rw [← marks_map_val,show (fields.leftMarks v).map Fin.val = _ from query_leftWord R input v]
  have rightRead (v : Fin g.rightVertices) :
      ((fields.rightMarks v).map (fun mark => P.rightFields.get mark (right v))).prod =
        ((input.val.marksAt true v.val).map (markFactor P.rightFields (right v))).prod := by
    rw [← marks_map_val,show (fields.rightMarks v).map Fin.val = _ from query_rightWord R input v]
  unfold assignmentWeight
  rw [edges]
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun v _ => leftRead v
  · exact Finset.prod_congr rfl fun v _ => rightRead v

/-- Contract a physical query by first summing its independent
private colours at each piece, leaving the common wire assignment.
The chart specifies the actual vertices and local factorization. -/
theorem query_value_eq_sum_localReads (R : ResiduePalette P) (input : Certified R)
    {W I : Type} [Fintype W] [Fintype I] {Private : I → Type} [∀ i, Fintype (Private i)]
    (chart : ((Fin input.val.graph.leftVertices → Fin l) × (Fin input.val.graph.rightVertices → Fin r)) ≃
      W × (∀ i, Private i))
    (factor : W → (i : I) → Private i → P.field.K)
    (weight : ∀ a, assignmentWeight (P := P) input.val a.1 a.2 =
      ∏ i, factor (chart a).1 i ((chart a).2 i)) :
    residueValue R (query R input) = ∑ w : W, ∏ i, ∑ a : Private i, factor w i a := by
  let term (a : (Fin input.val.graph.leftVertices → Fin l) × (Fin input.val.graph.rightVertices → Fin r)) :=
    assignmentWeight (P := P) input.val a.1 a.2
  let contracted (b : W × (∀ i, Private i)) := ∏ i, factor b.1 i (b.2 i)
  calc
    _ = assignedValue (P := P) input.val := query_value_eq_assignedValue R input
    _ = ∑ a, term a := (Fintype.sum_prod_type term).symm
    _ = ∑ b, contracted b := Fintype.sum_equiv chart term contracted weight
    _ = ∑ w, ∑ a, contracted (w,a) := Fintype.sum_prod_type contracted
    _ = _ := Finset.sum_congr rfl fun w _ => (Fintype.prod_sum (factor w)).symm

end SymPlGH.TwoSorted.NativeRailPlacement
