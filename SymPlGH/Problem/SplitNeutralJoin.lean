module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedUnionWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedCouponReduction
public import SymPlGH.Problem.TwoSorted.TwoSortedCouponCountConnectivity
public import SymPlGH.Problem.TwoSorted.TwoSortedUniformThicken

/-!
# Joining components with neutral bundles

Attach each component to the opposite-shore centre at its numbered anchor.
The centres are joined to each other. Each connector is replaced by a
bundle of width `N`, so the old degrees are unchanged modulo `N` and
the two new degrees are zero modulo `N`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.Algorithm.Pfaffian (EndpointStep)
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity (repeatWords repeatWords_length)

/-- The centre edge followed by one edge per original component anchor. -/
def PlaneInput.neutralJoinConnectors (input : PlaneInput) : GraphCode where
  leftVertices := input.val.leftVertices + 1
  rightVertices := input.val.rightVertices + 1
  edges := (input.val.leftVertices, input.val.rightVertices) ::
    input.completionAnchorNumbers.map input.val.numberedAnchorEdge

/-- Keep each original occurrence once and print each new connector `N` times. -/
def PlaneInput.neutralJoin (N : ℕ) (input : PlaneInput) : PlaneInput :=
  input.completionCouponSupport.replicateEdges 1 N

private def connectorCopyBlock (N : ℕ) (edge : ℕ × ℕ) (mark : Bool) : List (ℕ × ℕ) :=
  List.replicate (if mark then N else 1) edge

private theorem replicatedEdges_eq_zip (N : ℕ) (input : FlaggedPlaneInput) :
    (input.replicateEdges 1 N).val.edges =
      (input.val.1.val.edges.zipWith (connectorCopyBlock N) input.val.2).flatten := by
  change (List.ofFn fun e : Fin input.val.1.val.edges.length =>
    connectorCopyBlock N (input.val.1.val.edges.get e) (input.flag e)).flatten = _
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [input.property])
  intro index _ _
  simp only [List.getElem_ofFn, List.getElem_zipWith, FlaggedPlaneInput.flag]
  rfl

private theorem flatten_zipWith_connectorCopyBlock (N : ℕ) (edges : List (ℕ × ℕ))
    (mark : Bool) :
    (edges.zipWith (connectorCopyBlock N) (List.replicate edges.length mark)).flatten =
      repeatWords (if mark then N else 1) edges := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
    simp [List.replicate_succ, connectorCopyBlock, ih]

/-- The neutral join adds `N` copies of the connector edges. -/
theorem PlaneInput.neutralJoin_edges (N : ℕ) (input : PlaneInput) :
    (input.neutralJoin N).val.edges = input.val.edges ++ repeatWords N input.neutralJoinConnectors.edges := by
  rw [neutralJoin, replicatedEdges_eq_zip]
  let old := input.val.edges
  let connectors := input.neutralJoinConnectors.edges
  have supportEdges : input.completionCouponSupport.val.1.val.edges = old ++ connectors := rfl
  have supportFlags : input.completionCouponSupport.val.2 =
      List.replicate old.length false ++ List.replicate connectors.length true := by
    change input.val.numberedCouponFlags input.completionAnchorNumbers = _
    simp only [GraphCode.numberedCouponFlags, connectors, neutralJoinConnectors,
      List.length_cons, List.length_map, old]
  rw [supportEdges, supportFlags, List.zipWith_append (by simp), List.flatten_append,
    flatten_zipWith_connectorCopyBlock, flatten_zipWith_connectorCopyBlock]
  have singleCopies : repeatWords 1 old = old := by
    unfold repeatWords
    rw [show List.replicate 1 = (fun edge : ℕ × ℕ => [edge]) from funext (fun _ => rfl)]
    exact List.flatMap_singleton' old
  simp only [Bool.false_eq_true, ite_false, ite_true, singleCopies, old, connectors]

/-- The neutral join adds one left vertex. -/
@[simp] theorem PlaneInput.neutralJoin_leftVertices (N : ℕ) (input : PlaneInput) :
    (input.neutralJoin N).val.leftVertices = input.val.leftVertices + 1 := rfl

/-- The neutral join adds one right vertex. -/
@[simp] theorem PlaneInput.neutralJoin_rightVertices (N : ℕ) (input : PlaneInput) :
    (input.neutralJoin N).val.rightVertices = input.val.rightVertices + 1 := rfl

/-- The neutral join adds `N` times the number of anchors plus one edges. -/
theorem PlaneInput.neutralJoin_edgeCount (N : ℕ) (input : PlaneInput) :
    (input.neutralJoin N).val.edges.length =
      input.val.edges.length + N * (input.completionAnchorNumbers.length + 1) := by
  rw [input.neutralJoin_edges, List.length_append, repeatWords_length]
  simp only [neutralJoinConnectors, List.length_cons, List.length_map]

/-- Every vertex of the neutral join is connected to the left centre. -/
theorem PlaneInput.neutralJoin_connectedToLeftCenter (N : ℕ) (positive : 0 < N)
    (input : PlaneInput) (vertex : (input.neutralJoin N).val.vertices) :
    let joined := input.neutralJoin N
    let graph := joined.val.toGraph (Classical.choose joined.property)
    Relation.EqvGen (EndpointStep graph.src graph.dst) vertex (.inl (Fin.last input.val.leftVertices)) := by
  let support := input.completionCouponSupport
  let count (e : Fin support.val.1.val.edges.length) := if support.flag e then N else 1
  have positiveCount (e : Fin support.val.1.val.edges.length) : 0 < count e := by
    cases flag : support.flag e <;> simp [count, flag, positive]
  exact support.val.1.val.eqvGen_replicateEdgeOccurrences
    (Classical.choose support.val.1.property) count positiveCount
    (input.completionCouponAnchors.support_connected vertex)

/-- Append one fixed reference before building the common connected support. -/
def PlaneInput.neutralJoinWithReference (N : ℕ) (input reference : PlaneInput) : PlaneInput :=
  (input.disjointUnion reference).neutralJoin N

/-- The same reference union and bundle join on the public graph encoding. -/
def PlaneInput.neutralJoinReferenceProgram (N : ℕ) (reference : PlaneInput) :
    Program PlaneInput PlaneInput publicInputBits publicInputBits :=
  (flaggedReplicationProgram 1 N).comp
    (PlaneInput.completionCouponSupportProgram.comp reference.disjointUnionFixedRightProgram)

/-- Running `reference.neutralJoinReferenceProgram` on `input` returns
    `input.neutralJoinWithReference N reference`. -/
@[simp] theorem PlaneInput.neutralJoinReferenceProgram_run (N : ℕ) (input reference : PlaneInput) :
    (reference.neutralJoinReferenceProgram N).run input = input.neutralJoinWithReference N reference := rfl

/-- The neutral join adds `N` times the connector degree to each left degree. -/
theorem PlaneInput.neutralJoin_leftDegree (N : ℕ) (input : PlaneInput)
    (v : Fin (input.val.leftVertices + 1)) :
    (input.neutralJoin N).val.leftDegree v =
      (input.val.edges.filter (fun edge => decide (edge.1 = v.val))).length +
        N * input.neutralJoinConnectors.leftDegree v := by
  calc
    _ = ((input.neutralJoin N).val.edges.filter (fun edge => decide (edge.1 = v.val))).length :=
      GraphCode.leftDegree_eq_filterLength (input.neutralJoin N).val v
    _ = _ := by
      rw [input.neutralJoin_edges, List.filter_append, List.length_append]
      congr 1
      exact (GraphCode.leftDegree_eq_filterLength (input.neutralJoinConnectors.uniformThicken N) v).symm.trans
        (GraphCode.leftDegree_uniformThicken input.neutralJoinConnectors N v)

/-- The neutral join adds `N` times the connector degree to each right degree. -/
theorem PlaneInput.neutralJoin_rightDegree (N : ℕ) (input : PlaneInput)
    (v : Fin (input.val.rightVertices + 1)) :
    (input.neutralJoin N).val.rightDegree v =
      (input.val.edges.filter (fun edge => decide (edge.2 = v.val))).length +
        N * input.neutralJoinConnectors.rightDegree v := by
  calc
    _ = ((input.neutralJoin N).val.edges.filter (fun edge => decide (edge.2 = v.val))).length :=
      GraphCode.rightDegree_eq_filterLength (input.neutralJoin N).val v
    _ = _ := by
      rw [input.neutralJoin_edges, List.filter_append, List.length_append]
      congr 1
      exact (GraphCode.rightDegree_eq_filterLength (input.neutralJoinConnectors.uniformThicken N) v).symm.trans
        (GraphCode.rightDegree_uniformThicken input.neutralJoinConnectors N v)

/-- The neutral join keeps the left degrees of old vertices modulo `N`. -/
theorem PlaneInput.neutralJoin_oldLeftDegree_mod (N : ℕ) (input : PlaneInput)
    (v : Fin input.val.leftVertices) :
    (input.neutralJoin N).val.leftDegree v.castSucc % N = input.val.leftDegree v % N := by
  rw [input.neutralJoin_leftDegree, Nat.add_mul_mod_self_left, GraphCode.leftDegree_eq_filterLength]
  rfl

/-- The neutral join keeps the right degrees of old vertices modulo `N`. -/
theorem PlaneInput.neutralJoin_oldRightDegree_mod (N : ℕ) (input : PlaneInput)
    (v : Fin input.val.rightVertices) :
    (input.neutralJoin N).val.rightDegree v.castSucc % N = input.val.rightDegree v % N := by
  rw [input.neutralJoin_rightDegree, Nat.add_mul_mod_self_left, GraphCode.rightDegree_eq_filterLength]
  rfl

/-- The new left centre has degree divisible by `N`. -/
theorem PlaneInput.neutralJoin_leftCenterDegree_mod (N : ℕ) (input : PlaneInput) :
    (input.neutralJoin N).val.leftDegree (Fin.last input.val.leftVertices) % N = 0 := by
  rw [input.neutralJoin_leftDegree, Nat.add_mul_mod_self_left]
  have empty : input.val.edges.filter (fun edge => decide (edge.1 = input.val.leftVertices)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro edge membership
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp membership
    simpa using Nat.ne_of_lt ((Classical.choose input.property) i).1
  simp [empty]

/-- The new right centre has degree divisible by `N`. -/
theorem PlaneInput.neutralJoin_rightCenterDegree_mod (N : ℕ) (input : PlaneInput) :
    (input.neutralJoin N).val.rightDegree (Fin.last input.val.rightVertices) % N = 0 := by
  rw [input.neutralJoin_rightDegree, Nat.add_mul_mod_self_left]
  have empty : input.val.edges.filter (fun edge => decide (edge.2 = input.val.rightVertices)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro edge membership
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp membership
    simpa using Nat.ne_of_lt ((Classical.choose input.property) i).2
  simp [empty]

end SymPlGH.TwoSorted
