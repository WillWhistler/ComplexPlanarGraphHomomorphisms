module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleRawProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetRawAlignment

/-!
# Numeric alignment of the root-order bundle

The fixed-order row printer expands the established four-slot Gram
query in occurrence order. Its output has the same endpoints, parallel
edge multiplicities and private-centre numbering as the typed planar
bundle graph.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix

/-- The expansion of a raw constraint row: `k - 1` copies of label 0 for label 1, and one copy
    otherwise. -/
def rootBundleNumericExpand (k : ℕ) (row : RawConstraint) :
    List RawConstraint :=
  List.replicate (if row.label = 1 then k - 1 else 1)
    { row with label := 0 }

private theorem rawRootBundlePair_eq_expand
    (k n index : ℕ) (row : RawConstraint) :
    rawRootBundlePair k n index row =
      (rawTwoCentrePair n index row).flatMap
        (rootBundleNumericExpand k) := by
  simp [rawRootBundlePair, rawTwoCentrePair,
    rootBundleNumericExpand, List.flatMap_cons, List.append_assoc]

private theorem rawRootBundleConstraints_aux
    (k n start : ℕ) (rows : List RawConstraint) :
    (rows.mapIdx (fun i row => rawRootBundlePair k n (start + i) row)).flatten =
      ((rows.mapIdx (fun i row => rawTwoCentrePair n (start + i) row)).flatten).flatMap
        (rootBundleNumericExpand k) := by
  induction rows generalizing start with
  | nil => rfl
  | cons row rows ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.flatMap_append]
      rw [rawRootBundlePair_eq_expand]
      congr 1
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (start + 1)

/-- The physical root-bundle numeric row list is a fixed expansion of
the established four-slot numeric query. -/
theorem rawRootBundleConstraints_eq_expand
    (k n : ℕ) (rows : List RawConstraint) :
    rawRootBundleConstraints k n rows =
      (rawTwoCentreConstraints n rows).flatMap
        (rootBundleNumericExpand k) := by
  simpa [rawRootBundleConstraints, rawTwoCentreConstraints] using
    rawRootBundleConstraints_aux k n 0 rows


/-- Numeric row of one typed two-shore edge. -/
def rootBundleNumericTypedEdge {n m : ℕ}
    (edge : (Fin n × Fin m) × Bool) : RawConstraint :=
  { label := if edge.2 then 1 else 0,
    scope := [edge.1.1.val, n + edge.1.2.val] }

private theorem labelledTyped_numericRows
    {n m : ℕ} (edges : List ((Fin n × Fin m) × Bool)) :
    (BinaryPlanarCSP.Statement.RawCode.toNumeric
      (labelledBlockCSPRaw (graphCodeOfTypedLabelledEdges edges)
        (graphCodeOfTypedLabelledEdges_valid edges)
        (typedEdgeLabels edges))).constraints =
      edges.map rootBundleNumericTypedEdge := by
  apply List.ext_getElem
  · simp [BinaryPlanarCSP.Statement.RawCode.toNumeric,
      labelledBlockCSPRaw, graphCodeOfTypedLabelledEdges]
  · intro i hleft hright
    have hi : i < edges.length := by simpa using hright
    simp [BinaryPlanarCSP.Statement.RawCode.toNumeric,
      labelledBlockCSPRaw, graphCodeOfTypedLabelledEdges,
      blockEdgeOccurrence, typedEdgeLabels,
      BinaryPlanarCSP.Statement.ConstraintOccurrence.toNumeric,
      rootBundleNumericTypedEdge, List.getElem_ofFn,
      List.getElem_map, List.get_eq_getElem, Fin.cast]
    rfl


private theorem rootBundleNumericExpand_typed
    {n m : ℕ} (k : ℕ)
    (edges : List ((Fin n × Fin m) × Bool)) :
    (edges.map rootBundleNumericTypedEdge).flatMap (rootBundleNumericExpand k) =
      (expandConjugateBundleTypedEdges k edges).map rootBundleNumericTypedEdge := by
  simp only [List.flatMap_map, expandConjugateBundleTypedEdges,
    List.map_flatMap, List.map_replicate]
  apply List.flatMap_congr
  intro edge _
  rcases edge with ⟨ends, label⟩
  cases label <;>
    simp [rootBundleNumericExpand, rootBundleNumericTypedEdge]

/-- The paid numeric row is the exact occurrence-major edge list of
the typed root-bundle graph, with all labels erased to the base table. -/
theorem rawRootBundleConstraints_eq_typed
    (source : Code) (k : ℕ) :
    rawRootBundleConstraints k source.val.variableCount
      source.val.constraints =
      (expandConjugateBundleTypedEdges k
        (gramTwoCentreTypedEdges source)).map rootBundleNumericTypedEdge := by
  have hbase : rawTwoCentreConstraints source.val.variableCount
      source.val.constraints =
        (gramTwoCentreTypedEdges source).map rootBundleNumericTypedEdge := by
    have h := congrArg Prod.snd
      (rawTwoCentreFieldsProgram_eq_officialNumeric source)
    rw [rawTwoCentreFieldsProgram_run] at h
    simpa [SymPlGH.Problem.CSP.RawInstance.serialise,
      gramTwoCentreOfficialRaw, gramTwoCentreGraphCode] using
      h.trans (labelledTyped_numericRows
        (gramTwoCentreTypedEdges source))
  rw [rawRootBundleConstraints_eq_expand, hbase]
  exact rootBundleNumericExpand_typed k _


end SymPlGH.TwoSorted
