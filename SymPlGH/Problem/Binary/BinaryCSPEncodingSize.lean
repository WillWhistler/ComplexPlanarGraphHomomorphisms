module

public import SymPlGH.Problem.Binary.BinaryCSPPlanarity
public import SymPlGH.Statement.PlanarCountingEncodingProperties

/-!
# Source-paid size of the GH-to-binary-CSP query

Each GH edge prints one binary constraint with its two original
endpoint indices. The unary vertex header pays for isolated vertices.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open BinaryPlanarCSP.Statement

private theorem encodeList_length {α : Type}
    (encode : α → List Alphabet) (items : List α) :
    (PlanarCounting.Statement.encodeList encode items).length =
      2 + items.length + (items.map fun item => (encode item).length).sum := by
  induction items with
  | nil => simp [PlanarCounting.Statement.encodeList]
  | cons item items ih =>
      simp [PlanarCounting.Statement.encodeList, List.flatMap_cons,
        List.length_append] at ih ⊢
      omega

private theorem edgeOccurrence_encoding_length_le
    (g : GraphCode) (h : g.Valid) (edge : Fin g.edges.length) :
    (encodeConstraintOccurrence (graphEdgeOccurrence g h edge)).length ≤
      12 * (encodePair encodeNat encodeNat (g.edges.get edge)).length := by
  simp only [encodeConstraintOccurrence, encodePair_length,
    graphEdgeOccurrence, encodeVariable, encodeList_length,
    List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_append]
  have hzero : (encodeNat 0).length ≤ 2 := by
    decide
  omega

private theorem graphToBinaryCSPRaw_constraint_lengths_le
    (g : GraphCode) (h : g.Valid) :
    (((graphToBinaryCSPRaw g h).constraints.map
      fun occurrence => (encodeConstraintOccurrence occurrence).length).sum) ≤
      12 * ((g.edges.map fun ends =>
        (encodePair encodeNat encodeNat ends).length).sum) := by
  have hsource :
      (g.edges.map fun ends =>
        (encodePair encodeNat encodeNat ends).length).sum =
        ∑ edge : Fin g.edges.length,
          (encodePair encodeNat encodeNat (g.edges.get edge)).length := by
    conv_lhs => rw [← List.ofFn_get g.edges]
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  simp only [graphToBinaryCSPRaw, List.map_ofFn, List.sum_ofFn,
    hsource]
  calc
    (∑ edge : Fin g.edges.length,
      (encodeConstraintOccurrence (graphEdgeOccurrence g h edge)).length) ≤
        ∑ edge : Fin g.edges.length,
          12 * (encodePair encodeNat encodeNat (g.edges.get edge)).length := by
      apply Finset.sum_le_sum
      intro edge _
      exact edgeOccurrence_encoding_length_le g h edge
    _ = 12 * (∑ edge : Fin g.edges.length,
        (encodePair encodeNat encodeNat (g.edges.get edge)).length) := by
      rw [Finset.mul_sum]

/-- The binary-CSP query word is linearly bounded by the original GH
word. The bound holds for every valid graph code, including isolates. -/
theorem graphToBinaryCSPRaw_encoding_length_le
    (g : GraphCode) (h : g.Valid) :
    (encodeRawCode (graphToBinaryCSPRaw g h)).length ≤
      12 * (encodeGraphCode g).length := by
  have hsum := graphToBinaryCSPRaw_constraint_lengths_le g h
  have hout : (encodeRawCode (graphToBinaryCSPRaw g h)).length =
      g.vertices + 3 +
        (2 + g.edges.length +
          (((graphToBinaryCSPRaw g h).constraints.map
            fun occurrence => (encodeConstraintOccurrence occurrence).length).sum)) := by
    have hlist :
        (PlanarCounting.Statement.encodeList encodeConstraintOccurrence
          (graphToBinaryCSPRaw g h).constraints).length =
          2 + (graphToBinaryCSPRaw g h).constraints.length +
            (((graphToBinaryCSPRaw g h).constraints.map
              fun occurrence =>
                (encodeConstraintOccurrence occurrence).length).sum) := by
      exact encodeList_length encodeConstraintOccurrence
        (graphToBinaryCSPRaw g h).constraints
    calc
      (encodeRawCode (graphToBinaryCSPRaw g h)).length =
          g.vertices +
            (PlanarCounting.Statement.encodeList encodeConstraintOccurrence
              (graphToBinaryCSPRaw g h).constraints).length + 3 := by
        simp only [encodeRawCode, encodePair_length,
          encodeUnaryNat_length, graphToBinaryCSPRaw_variableCount]
      _ = g.vertices +
            (2 + (graphToBinaryCSPRaw g h).constraints.length +
              (((graphToBinaryCSPRaw g h).constraints.map
                fun occurrence =>
                  (encodeConstraintOccurrence occurrence).length).sum)) + 3 := by
        rw [hlist]
      _ = _ := by
        rw [graphToBinaryCSPRaw_constraints_length]
        omega
  have hin : (encodeGraphCode g).length =
      g.vertices + 3 +
        (2 + g.edges.length +
          ((g.edges.map fun ends =>
            (encodePair encodeNat encodeNat ends).length).sum)) := by
    simp [encodeGraphCode, encodePair_length,
      encodeUnaryNat_length, encodeList_length]
    omega
  rw [hout, hin]
  omega

/-- The encoded binary CSP input of a plane graph input is at most twelve times as long as the
    encoding of the graph input. -/
theorem toBinaryCSPInput_encoding_length_le
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    (BinaryPlanarCSP.Statement.encodePlaneInput
      (binaryPresentation P)
      (PlaneGraphInput.toBinaryCSPInput P input)).length ≤
        12 * (encodePlaneGraphInput input).length := by
  exact graphToBinaryCSPRaw_encoding_length_le input.val
    (Classical.choose input.property)

end SymPlGH.GHStatement
