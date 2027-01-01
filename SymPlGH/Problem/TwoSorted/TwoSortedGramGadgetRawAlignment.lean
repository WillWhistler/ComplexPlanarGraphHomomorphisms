module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetRawProgram
public import SymPlGH.Problem.Planar.PlanarBinaryCSPNumericGraph

/-!
# Numeric row alignment for the official two-centre query

The source-paid structured writer and the official dependent CSP code
use the same occurrence order, labels, endpoints and private centres.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem fourRows_eq_ofFn {α : Type} (m : ℕ)
    (f : Fin (m * 4) → α) :
    (List.ofFn fun e : Fin m =>
      [f (finProdFinEquiv (e, 0)),
       f (finProdFinEquiv (e, 1)),
       f (finProdFinEquiv (e, 2)),
       f (finProdFinEquiv (e, 3))]).flatten =
      List.ofFn f := by
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext e
  simp [List.ofFn_succ, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private def officialNumericAt (source : Code)
    (pair : Fin (edgesOfCode source).length × Fin 4) : RawConstraint :=
  (blockEdgeOccurrence (gramTwoCentreGraphCode source)
    (gramTwoCentreGraphCode_valid source)
    (typedEdgeLabels (gramTwoCentreTypedEdges source))
    (Fin.cast (gramTwoCentreGraphCode_edges_length source).symm
      (finProdFinEquiv pair))).toNumeric

private theorem typedEdgeLabels_pair (source : Code)
    (pair : Fin (edgesOfCode source).length × Fin 4) :
    typedEdgeLabels (gramTwoCentreTypedEdges source)
        (Fin.cast (gramTwoCentreGraphCode_edges_length source).symm
          (finProdFinEquiv pair)) =
      gramSlotConjugate pair.2 := by
  unfold typedEdgeLabels
  change ((gramTwoCentreTypedEdges source).get
    (Fin.cast (gramTwoCentreTypedEdges_length source).symm
      (finProdFinEquiv pair))).2 = gramSlotConjugate pair.2
  exact congrArg (fun edge => edge.2)
    (gramTwoCentreTypedEdges_get source pair)

private theorem officialNumericAt_eq (source : Code)
    (pair : Fin (edgesOfCode source).length × Fin 4) :
    officialNumericAt source pair =
      { label := if gramSlotConjugate pair.2 then 1 else 0,
        scope :=
          [(if gramSlotSecondEndpoint pair.2 then
              (edgesOfCode source)[pair.1].2 else
              (edgesOfCode source)[pair.1].1).val,
           source.val.variableCount +
              (finProdFinEquiv
                (pair.1, if gramSlotSecondCentre pair.2 then
                  (1 : Fin 2) else (0 : Fin 2))).val] } := by
  have hlabel := typedEdgeLabels_pair source pair
  have hedge := gramTwoCentreGraphCode_edge_get source pair
  simp only [officialNumericAt, blockEdgeOccurrence,
    BinaryPlanarCSP.Statement.ConstraintOccurrence.toNumeric,
    List.map_cons, List.map_nil, Fin.val_castAdd, Fin.val_natAdd]
  simp only [gramTwoCentreGraphCode] at hlabel hedge ⊢
  simp only [hlabel, hedge]
  rfl

private theorem rawTwoCentrePair_eq_officialSlotRow
    (source : Code) (e : Fin (edgesOfCode source).length) :
    rawTwoCentrePair source.val.variableCount e.val
      ({ label := 0,
         scope := [(edgesOfCode source)[e].1.val,
           (edgesOfCode source)[e].2.val] } : RawConstraint) =
      [officialNumericAt source (e, 0),
       officialNumericAt source (e, 1),
       officialNumericAt source (e, 2),
       officialNumericAt source (e, 3)] := by
  simp [rawTwoCentrePair, officialNumericAt_eq,
    gramSlotConjugate, gramSlotSecondCentre,
    gramSlotSecondEndpoint, finProdFinEquiv_apply_val]
  omega

/-- The physical raw fields are the exact numeric fields of the
official fixed-palette CSP query. -/
theorem rawTwoCentreFieldsProgram_eq_officialNumeric
    (source : Code) :
    rawTwoCentreFieldsProgram.run source.val =
      (BinaryPlanarCSP.Statement.RawCode.toNumeric
        (gramTwoCentreOfficialRaw source)).serialise := by
  rw [rawTwoCentreFieldsProgram_run]
  rw [source_constraints_eq_edge_rows]
  dsimp [gramTwoCentreOfficialRaw,
    BinaryPlanarCSP.Statement.RawCode.toNumeric,
    RawInstance.serialise,
    labelledBlockCSPRaw]
  congr 1
  · simp
    omega
  · let edges := edgesOfCode source
    calc
      rawTwoCentreConstraints source.val.variableCount
          ((edgesOfCode source).map fun edge =>
            ({ label := 0, scope := [edge.1.val, edge.2.val] } :
              RawConstraint)) =
          (List.ofFn fun e : Fin edges.length =>
            rawTwoCentrePair source.val.variableCount e.val
              ({ label := 0,
                 scope := [edges[e].1.val, edges[e].2.val] } :
                RawConstraint)).flatten := by
        simp [rawTwoCentreConstraints, List.mapIdx_eq_ofFn,
          List.getElem_map, edges]
      _ = (List.ofFn fun e : Fin edges.length =>
            [officialNumericAt source (e, 0),
             officialNumericAt source (e, 1),
             officialNumericAt source (e, 2),
             officialNumericAt source (e, 3)]).flatten := by
        congr 1
        congr 1
        funext e
        exact rawTwoCentrePair_eq_officialSlotRow source e
      _ = List.ofFn (fun i : Fin (edges.length * 4) =>
            officialNumericAt source (finProdFinEquiv.symm i)) := by
        simpa only [Equiv.symm_apply_apply] using
          (fourRows_eq_ofFn edges.length
            (fun i : Fin (edges.length * 4) =>
              officialNumericAt source (finProdFinEquiv.symm i)))
      _ = _ := by
        let typed := gramTwoCentreTypedEdges source
        let g := graphCodeOfTypedLabelledEdges typed
        let h := graphCodeOfTypedLabelledEdges_valid typed
        let labels := typedEdgeLabels typed
        change (List.ofFn fun i : Fin (edges.length * 4) =>
            officialNumericAt source (finProdFinEquiv.symm i)) =
          (List.ofFn (blockEdgeOccurrence g h labels)).map
            BinaryPlanarCSP.Statement.ConstraintOccurrence.toNumeric
        rw [List.map_ofFn]
        apply List.ext_getElem
        · simp [g, typed, graphCodeOfTypedLabelledEdges,
            edgesOfCode_length, edges]
        · intro i hiLeft hiRight
          have hL : i < edges.length * 4 := by
            simpa only [List.length_ofFn] using hiLeft
          have hR : i < g.edges.length := by
            simpa only [List.length_ofFn] using hiRight
          simp only [List.getElem_ofFn]
          change officialNumericAt source
            (finProdFinEquiv.symm ⟨i, hL⟩) =
              (blockEdgeOccurrence g h labels ⟨i, hR⟩).toNumeric
          unfold officialNumericAt
          congr 1
          congr 1
          apply Fin.ext
          simp
          omega

end SymPlGH.TwoSorted
