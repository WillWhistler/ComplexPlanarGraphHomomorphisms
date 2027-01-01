module

public import SymPlGH.Problem.Binary.BinaryCSPEncodingSize

/-!
# Physical word specification for the GH-to-binary-CSP writer

The graph conversion reads an edge's two natural-number words without
arithmetic. The binary constraint word inserts fixed delimiters around
those same words. These equations expose the exact byte transformation
for a finite TM2 implementation.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open BinaryPlanarCSP.Statement

/-- One edge converted to the corresponding binary-constraint word,
without any dependence on a graph-validity proof. -/
def encodeEdgeAsBinaryConstraint (edge : ℕ × ℕ) : List Alphabet :=
  encodePair encodeNat
    (encodeList (fun n : ℕ =>
      encodeNat n ++ [Computability.Γ'.ket]))
    (0, [edge.1, edge.2])

/-- The fixed token insertion around the unchanged endpoint words. -/
theorem encodeEdgeAsBinaryConstraint_eq (edge : ℕ × ℕ) :
    encodeEdgeAsBinaryConstraint edge =
      [Computability.Γ'.bra, Computability.Γ'.comma,
        Computability.Γ'.bra, Computability.Γ'.comma] ++
      encodeNat edge.1 ++
      [Computability.Γ'.ket, Computability.Γ'.comma] ++
      encodeNat edge.2 ++
      [Computability.Γ'.ket, Computability.Γ'.ket,
        Computability.Γ'.ket] := by
  simp [encodeEdgeAsBinaryConstraint, encodePair,
    encodeList, encodeNat, List.append_assoc]
  decide

/-- Every GH edge prints one binary-constraint word, while the unary
vertex header and outer list framing stay in their original positions. -/
theorem graphToBinaryCSPRaw_encode
    (g : GraphCode) (h : g.Valid) :
    encodeRawCode (graphToBinaryCSPRaw g h) =
      encodePair encodeUnaryNat
        (encodeList encodeEdgeAsBinaryConstraint)
        (g.vertices, g.edges) := by
  simp only [encodeRawCode, encodePair,
    graphToBinaryCSPRaw_variableCount]
  have hlist :
      (graphToBinaryCSPRaw g h).constraints.map
          encodeConstraintOccurrence =
        g.edges.map encodeEdgeAsBinaryConstraint := by
    calc
      _ = List.ofFn
          (fun e : Fin g.edges.length =>
            encodeEdgeAsBinaryConstraint (g.edges.get e)) := by
        simp only [graphToBinaryCSPRaw, List.map_ofFn]
        congr 1
      _ = g.edges.map encodeEdgeAsBinaryConstraint := by
        conv_rhs => rw [← List.ofFn_get g.edges]
        simp only [List.map_ofFn, Function.comp_def]
  have hflat := congrArg
    (fun xs : List (List Alphabet) =>
      xs.flatMap (fun word => Computability.Γ'.comma :: word)) hlist
  rw [List.flatMap_map, List.flatMap_map] at hflat
  have hrow := congrArg
    (fun word : List Alphabet =>
      [Computability.Γ'.bra] ++ word ++
        [Computability.Γ'.ket]) hflat
  exact congrArg
    (fun row : List Alphabet =>
      [Computability.Γ'.bra] ++ encodeUnaryNat g.vertices ++
        [Computability.Γ'.comma] ++ row ++
        [Computability.Γ'.ket]) hrow

/-- The public query word is the same raw edge-word transform, with no
coefficient-field or planarity proof appearing in its bytes. -/
theorem toBinaryCSPInput_encode
    {q : ℕ} (P : Presentation q) (input : PlaneGraphInput) :
    BinaryPlanarCSP.Statement.encodePlaneInput
      (binaryPresentation P)
      (PlaneGraphInput.toBinaryCSPInput P input) =
        encodePair encodeUnaryNat
          (encodeList encodeEdgeAsBinaryConstraint)
          (input.val.vertices, input.val.edges) := by
  exact graphToBinaryCSPRaw_encode input.val
    (Classical.choose input.property)

end SymPlGH.GHStatement
