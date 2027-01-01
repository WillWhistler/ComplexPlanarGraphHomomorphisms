module

public import SymPlGH.Problem.Matching.MatchingRawCodeSkewMatrixProgram
public import SymPlGH.Problem.Matching.MatchingLoopPartition

/-!
# Numeric edge endpoints agree with matching RawCode incidence

The numeric producer looks up each right-row edge label in the unique
left port table. On a well-formed matching code this lookup returns the
same left vertex as the proof-side port equivalence.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

private theorem numericRightPortLabel_eq_edgeAt
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    (((code.right.map Row.toNumeric)[row.val]?.getD (0, [])).2[
      flag.val]?.getD 0) =
      (edgeAt code.right
        (rightFlagPortEquiv degrees weights code hcode
          (row, flag))).val := by
  have hlen := rightRow_arity_two degrees weights code hcode row
  have hflag : flag.val < (code.right.get row).ports.length := by
    rw [hlen]
    exact flag.isLt
  simp [Row.toNumeric, rightFlagPortEquiv,
    Equiv.sigmaEquivProdOfEquiv,
    Equiv.sigmaCongrRight, finCongr,
    edgeAt]
  have hflag' : flag.val < code.right[row.val].ports.length := by
    simpa only [List.get_eq_getElem] using hflag
  rw [List.getElem?_eq_getElem hflag']
  rfl

/-- A numeric right-row port resolves to precisely its proof-side left
endpoint vertex. This includes loop rows and parallel labelled edges. -/
theorem numericMatchingEndpoint_eq_endpointVertex
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (row : Fin code.right.length) (flag : Fin 2) :
    (numericPortLookup
      (((code.right.map Row.toNumeric)[row.val]?.getD
        (0, [])).2[flag.val]?.getD 0)
      (numericPortTable (code.left.map Row.toNumeric))).2.1 =
      (endpointVertex degrees weights code hcode
        row flag).val := by
  let rightPosition :=
    rightFlagPortEquiv degrees weights code hcode (row, flag)
  let edge := edgeAt code.right rightPosition
  let leftPosition :=
    (sidePortEquiv code.left hcode.2.2.1).symm edge
  have hleftEdge : edgeAt code.left leftPosition = edge := by
    exact (sidePortEquiv code.left
      hcode.2.2.1).apply_symm_apply edge
  have hlookup := numericPortLookup_rawRows
    code.left hcode.2.2.1 leftPosition
  rw [hleftEdge] at hlookup
  rw [numericRightPortLabel_eq_edgeAt
    degrees weights code hcode row flag]
  rw [hlookup]
  change leftPosition.1.val =
    (endpointVertex degrees weights code hcode
      row flag).val
  rfl

/-- Exact numeric record for one physical right row, before comparison
with the proof-side dummy-edge and reorientation conventions. -/
theorem numericMatchingWeightedEdge_rawRow
    {K : Type} [Field K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (toggles : List Bool)
    (row : Fin code.right.length) :
    let source := endpointVertex degrees weights code hcode row 0
    let target := endpointVertex degrees weights code hcode row 1
    let weight := weights.getD (code.right.get row).label 0
    let signed :=
      if toggles[row.val]?.getD false then -weight else weight
    numericMatchingWeightedEdge
      (numericPortTable (code.left.map Row.toNumeric))
      weights toggles
      (row.val, (code.right.get row).toNumeric) =
        ((source.val, target.val),
          if source = target then 0 else signed) := by
  let numericRight :=
    (code.right.get row).toNumeric
  have hnumeric :
      (code.right.map Row.toNumeric)[row.val]?.getD
        (0, []) = numericRight := by
    simp [numericRight]
  have hsource :
      (numericPortLookup
        (numericRight.2[0]?.getD 0)
        (numericPortTable
          (code.left.map Row.toNumeric))).2.1 =
        (endpointVertex degrees weights code hcode
          row 0).val := by
    rw [← hnumeric]
    exact numericMatchingEndpoint_eq_endpointVertex
      degrees weights code hcode row 0
  have htarget :
      (numericPortLookup
        (numericRight.2[1]?.getD 0)
        (numericPortTable
          (code.left.map Row.toNumeric))).2.1 =
        (endpointVertex degrees weights code hcode
          row 1).val := by
    rw [← hnumeric]
    exact numericMatchingEndpoint_eq_endpointVertex
      degrees weights code hcode row 1
  have hlabel : numericRight.1 =
      (code.right.get row).label := by
    simp [numericRight, Row.toNumeric]
  dsimp only [numericMatchingWeightedEdge]
  rw [hsource, htarget, hlabel]
  simp [Fin.ext_iff, List.getD]

/-- For distinct endpoints, the numeric skew contribution of an oriented edge equals the
    corresponding skew adjacency entry. -/
theorem numericSkewEdgeTerm_oriented
    {K : Type} [AddCommGroup K]
    {n : ℕ}
    (source target : Fin n)
    (hdistinct : source ≠ target)
    (weight : K) (flip : Bool)
    (row column : Fin n) :
    numericSkewEdgeTerm (row.val, column.val)
      ((source.val, target.val),
        if flip then -weight else weight) =
      edgeEntry
        (if flip then
          (⟨source, target, hdistinct, weight⟩ : Edge K n).reverse
         else
          (⟨source, target, hdistinct, weight⟩ : Edge K n))
        row column := by
  cases flip with
  | false =>
      simp [numericSkewEdgeTerm, edgeEntry,
        Fin.ext_iff]
  | true =>
      by_cases hforward : row = source ∧ column = target
      · rcases hforward with ⟨rfl, rfl⟩
        simp [numericSkewEdgeTerm, edgeEntry,
          Edge.reverse, hdistinct]
      · by_cases hreverse : row = target ∧ column = source
        · rcases hreverse with ⟨rfl, rfl⟩
          have hne : row.val ≠ column.val :=
            Fin.val_injective.ne hdistinct.symm
          simp [numericSkewEdgeTerm, edgeEntry,
            Edge.reverse, hne]
        · have hforwardVal :
              ¬(row.val = source.val ∧
                column.val = target.val) := by
            simpa only [Fin.ext_iff] using hforward
          have hreverseVal :
              ¬(row.val = target.val ∧
                column.val = source.val) := by
            simpa only [Fin.ext_iff] using hreverse
          simp [numericSkewEdgeTerm, edgeEntry,
            Edge.reverse, hforward,
            hreverse, hforwardVal, hreverseVal]

/-- A loop of weight zero contributes `0` to every numeric skew cell. -/
theorem numericSkewEdgeTerm_loopZero
    {K : Type} [AddGroup K]
    (source : ℕ) (row column : ℕ) :
    numericSkewEdgeTerm (row, column)
      ((source, source), (0 : K)) = 0 := by
  simp [numericSkewEdgeTerm]

/-- Each numeric edge contribution equals the corresponding proof-side
reoriented edge contribution, including zeroed loop rows. -/
theorem numericMatchingWeightedEdge_term_eq_reoriented
    {K : Type} [Field K]
    {m : ℕ}
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hvertices : code.left.length = 2 * m)
    (toggles : List Bool)
    (edge : Fin code.right.length)
    (row column : Fin (2 * m)) :
    numericSkewEdgeTerm (row.val, column.val)
      (numericMatchingWeightedEdge
        (numericPortTable (code.left.map Row.toNumeric))
        weights toggles
        (edge.val, (code.right.get edge).toNumeric)) =
      edgeEntry
        (reorientEdges
          (allMatchingGraphEdges degrees weights code hcode
            hvertices)
          (fun edge => toggles[edge.val]?.getD false)
          edge)
        row column := by
  let source := endpointVertex degrees weights code hcode edge 0
  let target := endpointVertex degrees weights code hcode edge 1
  let weight := weights.getD (code.right.get edge).label 0
  let flip := toggles[edge.val]?.getD false
  have hraw := numericMatchingWeightedEdge_rawRow
    degrees weights code hcode toggles edge
  change numericMatchingWeightedEdge
      (numericPortTable (code.left.map Row.toNumeric))
      weights toggles
      (edge.val, (code.right.get edge).toNumeric) =
        ((source.val, target.val),
          if source = target then 0 else
            if flip then -weight else weight) at hraw
  rw [hraw]
  by_cases hzero : m = 0
  · have hlength : code.left.length = 0 := by omega
    let impossible : Fin 0 :=
      finCongr hlength source
    exact impossible.elim0
  · have hpositive : 0 < m := by omega
    by_cases hloop : source = target
    · have hleft :
          numericSkewEdgeTerm (row.val, column.val)
            ((source.val, target.val),
              if source = target then 0 else
                if flip then -weight else weight) = 0 := by
        simp [hloop, numericSkewEdgeTerm_loopZero]
      rw [hleft]
      have hloopRaw :
          endpointVertex degrees weights code hcode edge 0 =
            endpointVertex degrees weights code hcode edge 1 := hloop
      have hw :
          (reorientEdges
            (allMatchingGraphEdges degrees weights code hcode
              hvertices)
            (fun edge => toggles[edge.val]?.getD false)
            edge).weight = 0 := by
        simp [allMatchingGraphEdges, hzero,
          weightedGraphEdgesWithLoopZeros,
          hloopRaw, reorientEdges,
          Edge.reverse, dummyZeroEdge]
        split_ifs <;> rfl
      simp [edgeEntry, hw]
    · simp only [ite_eq_right hloop]
      have hnonloopRaw :
          endpointVertex degrees weights code hcode edge 0 ≠
            endpointVertex degrees weights code hcode edge 1 := hloop
      have hfin :
          numericSkewEdgeTerm (row.val, column.val)
            ((source.val, target.val),
              if flip then -weight else weight) =
            edgeEntry
              (if flip then
                (⟨finCongr hvertices source,
                  finCongr hvertices target,
                  (finCongr hvertices).injective.ne hloop,
                  weight⟩ : Edge K (2 * m)).reverse
               else
                (⟨finCongr hvertices source,
                  finCongr hvertices target,
                  (finCongr hvertices).injective.ne hloop,
                  weight⟩ : Edge K (2 * m)))
              row column := by
        simpa [source, target, finCongr]
          using numericSkewEdgeTerm_oriented
            (finCongr hvertices source)
            (finCongr hvertices target)
            ((finCongr hvertices).injective.ne hloop)
            weight flip row column
      rw [hfin]
      simp [allMatchingGraphEdges, hzero,
        weightedGraphEdgesWithLoopZeros,
        hnonloopRaw, reorientEdges, source,
        target, weight, flip]

end SymPlGH.Problem.Matching
