module

public import SymPlGH.Problem.Planar.PlanarHomComparison
public import SymPlGH.Statement.PlanarCountingEncodingProperties
public import SymPlGH.Statement.EncodingSize
public import PlanarHom.GraphCode

/-!
# Length comparison for the two planar GH graph encodings

The public challenge and the copied PlanarHom graph use the same unary
vertex count and binary endpoints, but different list and pair delimiters.
Their canonical word lengths differ by at most a constant factor. This is
only a size comparison; a machine converting the words is supplied separately.
-/

@[expose] public section

namespace PlanarCounting.Statement

private abbrev oldEdgeEncoding :=
  PlanarHom.Complexity.BitEncoding.nat.prod
    PlanarHom.Complexity.BitEncoding.nat

private theorem oldEdge_length_le (e : ℕ × ℕ) :
    (oldEdgeEncoding.encode e).length ≤
      2 * (encodePair encodeNat encodeNat e).length := by
  simp only [oldEdgeEncoding,
    PlanarHom.Complexity.BitEncoding.prod_length,
    PlanarHom.Complexity.BitEncoding.nat,
    PlanarCounting.Statement.encodePair_length,
    encodeNat, List.length_map]
  omega

private theorem oldEdge_lengths_le (edges : List (ℕ × ℕ)) :
    (edges.map fun e => (oldEdgeEncoding.encode e).length).sum ≤
      2 * (edges.map fun e =>
        (encodePair encodeNat encodeNat e).length).sum := by
  induction edges with
  | nil => simp
  | cons e edges ih =>
      simp only [List.map_cons, List.sum_cons]
      have h := oldEdge_length_le e
      omega

private theorem oldList_length (edges : List (ℕ × ℕ)) :
    (oldEdgeEncoding.list.encode edges).length =
      2 * (Computability.encodeNat edges.length).length + 1 +
        2 * (edges.map fun e => (oldEdgeEncoding.encode e).length).sum +
          edges.length := by
  simp only [PlanarHom.Complexity.BitEncoding.list,
    PlanarHom.Complexity.BitEncoding.nat, List.length_append,
    PlanarHom.Complexity.BitEncoding.frame_length,
    PlanarHom.Complexity.BitEncoding.frames_length,
    List.map_map, List.length_map, Function.comp_def]
  omega

private theorem newList_length_cons (e : ℕ × ℕ)
    (edges : List (ℕ × ℕ)) :
    (encodeList (encodePair encodeNat encodeNat) (e :: edges)).length =
      1 + (encodePair encodeNat encodeNat e).length +
        (encodeList (encodePair encodeNat encodeNat) edges).length := by
  simp [encodeList, List.flatMap_cons]
  omega

private theorem newList_length (edges : List (ℕ × ℕ)) :
    (encodeList (encodePair encodeNat encodeNat) edges).length =
      2 + edges.length +
        (edges.map fun e =>
          (encodePair encodeNat encodeNat e).length).sum := by
  induction edges with
  | nil => simp [encodeList]
  | cons e edges ih =>
      rw [newList_length_cons]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem oldList_length_le (edges : List (ℕ × ℕ)) :
    (oldEdgeEncoding.list.encode edges).length ≤
      4 * (encodeList (encodePair encodeNat encodeNat) edges).length := by
  rw [oldList_length, newList_length]
  have hheader : (Computability.encodeNat edges.length).length ≤
      edges.length + 1 := by
    simpa [SymPlGH.Statement.encodeNat] using
      SymPlGH.Statement.encodeNat_length_le_self_add_one edges.length
  have hedge := oldEdge_lengths_le edges
  omega

/-- The copied PlanarHom graph code is linearly bounded by the public
challenge's code, even with loops, parallel edges and isolates. -/
theorem planarHomGraphCode_length_le (g : GraphCode) :
    (PlanarHom.Complexity.GraphCode.encoding.encode
      ⟨g.vertices, g.edges⟩).length ≤
      4 * (encodeGraphCode g).length := by
  simp only [PlanarHom.Complexity.GraphCode.encoding,
    PlanarHom.Complexity.BitEncoding.retract,
    PlanarHom.Complexity.BitEncoding.prod_length,
    PlanarHom.Complexity.BitEncoding.unaryNat_length,
    encodeGraphCode, PlanarCounting.Statement.encodePair_length,
    encodeUnaryNat_length]
  have h := oldList_length_le g.edges
  simp only [oldEdgeEncoding] at h
  omega

end PlanarCounting.Statement
