module

public import SymPlGH.Problem.ColumnCornerFiniteQuery

/-!
# Exact value of the labelled row-corner word

Each added occurrence reads the projector at the column endpoint of
its old edge and the column endpoint of its row successor. The original
edge factors, unary factors and vertex weights retain their literal
contributions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ColumnCorners

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

section Value

variable {C K : Type} [Fintype C] [CommSemiring K]

/-- Label zero keeps the cross interaction. Label one reads the chord. -/
def cornerTables (A project : Matrix C C K) (i : Fin 2) : Matrix C C K :=
  if i = 0 then A else project

/-- The factor for an added chord on a single source assignment. -/
def cornerEntry (g : MixedCode) {u : ℕ} (valid : g.Valid 1 u)
    (project : Matrix C C K) (colour : Fin g.vertices → C)
    (e : Fin g.edges.length) : K :=
  let graph := g.toMultiGraph valid
  let next := (SymPlGH.Medial.computedRotation g valid (e, true)).1
  project (colour (graph.dst e)) (colour (graph.dst next))

/-- The source weight includes every unmodified edge, vertex and mark. -/
def sourceAssignmentWeight (g : MixedCode) {u : ℕ}
    (A : Matrix C C K) (U : Fin u → C → K) (w : C → K)
    (colour : Fin g.vertices → C) : K :=
  (∏ v, w (colour v)) *
    (g.edges.map (binaryValue g.vertices 1 (fun _ => A) colour)).prod *
    (g.unaries.map (unaryValue g.vertices u U colour)).prod

omit [Fintype C] in
private theorem binaryValue_old (g : MixedCode) {u : ℕ} (valid : g.Valid 1 u)
    (A Q : Matrix C C K) (colour : Fin g.vertices → C)
    (e : ℕ × (ℕ × ℕ)) (member : e ∈ g.edges) :
    binaryValue g.vertices 2 (cornerTables A Q) colour e =
      binaryValue g.vertices 1 (fun _ => A) colour e := by
  obtain ⟨left, right, label⟩ := valid.1 e member
  have successor : e.2.2 < 2 := by omega
  have zero : e.2.2 = 0 := by omega
  unfold binaryValue
  rw [dite_eq_left ⟨left, right, successor⟩, dite_eq_left ⟨left, right, label⟩]
  have i : (⟨e.2.2, successor⟩ : Fin 2) = 0 := Fin.ext zero
  rw [cornerTables, ite_eq_left i]

omit [Fintype C] in
private theorem binaryValue_corner (g : MixedCode) {u : ℕ} (valid : g.Valid 1 u)
    (A Q : Matrix C C K) (colour : Fin g.vertices → C)
    (e : Fin g.edges.length) :
    binaryValue g.vertices 2 (cornerTables A Q) colour (cornerArc g e.val) =
      cornerEntry g valid Q colour e := by
  let next := (SymPlGH.Medial.computedRotation g valid (e, true)).1
  have first := (valid.1 _ (List.get_mem g.edges e)).2.1
  have second := (valid.1 _ (List.get_mem g.edges next)).2.1
  have read : cornerArc g e.val = ((g.edges.get e).2.1, (g.edges.get next).2.1, 1) :=
    cornerArc_read g valid e
  rw [read]
  unfold binaryValue
  rw [dite_eq_left ⟨first, second, show 1 < 2 by decide⟩, cornerTables]
  change (if (1 : Fin 2) = 0 then A else Q)
    (colour ⟨(g.edges.get e).2.1, first⟩) (colour ⟨(g.edges.get next).2.1, second⟩) = _
  rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  rfl

omit [Fintype C] in
/-- The appended edge word factors into the original edge product
and one chord factor at each original occurrence. -/
theorem edgeProduct_addCornerArcs (g : MixedCode) {u : ℕ} (valid : g.Valid 1 u)
    (A Q : Matrix C C K) (colour : Fin g.vertices → C) :
    ((addCornerArcs g).edges.map
        (binaryValue g.vertices 2 (cornerTables A Q) colour)).prod =
      (g.edges.map (binaryValue g.vertices 1 (fun _ => A) colour)).prod *
        ∏ e : Fin g.edges.length, cornerEntry g valid Q colour e := by
  change ((g.edges ++ (List.range g.edges.length).map (cornerArc g)).map
    (binaryValue g.vertices 2 (cornerTables A Q) colour)).prod = _
  rw [List.map_append, List.prod_append]
  have old : g.edges.map (binaryValue g.vertices 2 (cornerTables A Q) colour) =
      g.edges.map (binaryValue g.vertices 1 (fun _ => A) colour) :=
    List.map_congr_left (fun e member => binaryValue_old g valid A Q colour e member)
  have rows : (List.range g.edges.length).map (cornerArc g) =
      List.ofFn (fun e : Fin g.edges.length => cornerArc g e.val) := by
    rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  have fresh : (((List.range g.edges.length).map (cornerArc g)).map
        (binaryValue g.vertices 2 (cornerTables A Q) colour)).prod =
        ∏ e : Fin g.edges.length, cornerEntry g valid Q colour e := by
    rw [rows, List.map_ofFn, List.prod_ofFn]
    apply Finset.prod_congr rfl
    intro e _
    exact binaryValue_corner g valid A Q colour e
  rw [old, fresh]

/-- The projector of a finite classification of column labels. -/
def cornerProjector {W : Type} (classOf : C → W) (scale : K) : Matrix C C K :=
  fun x y => if classOf x = classOf y then scale else 0

end Value

end SymPlGH.TwoSorted.ColumnCorners
