module

public import SymPlGH.Problem.Planar.PlanarHomMixedComparison
public import SymPlGH.Problem.Graph.GraphEncodingSize

/-!
# Source-paid size of the one-label mixed GH code

The mixed instance adds a fixed zero label to each source edge and an
empty unary list. Its binary word has linear size in the official GH
word, including graphs with many isolated vertices.
-/

@[expose] public section

namespace PlanarCounting.Statement

private abbrev oldEdgeEncoding :=
  PlanarHom.Complexity.BitEncoding.nat.prod
    PlanarHom.Complexity.BitEncoding.nat

private abbrev mixedEdgeEncoding :=
  PlanarHom.Complexity.BitEncoding.nat.prod
    (PlanarHom.Complexity.BitEncoding.nat.prod
      PlanarHom.Complexity.BitEncoding.nat)

private theorem mixedEdge_length_le (ends : ℕ × ℕ) :
    (mixedEdgeEncoding.encode
      (ends.1, (ends.2, 0))).length ≤
      4 * (oldEdgeEncoding.encode ends).length := by
  simp only [mixedEdgeEncoding, oldEdgeEncoding,
    PlanarHom.Complexity.BitEncoding.prod_length,
    PlanarHom.Complexity.BitEncoding.nat]
  have hzero : (Computability.encodeNat 0).length ≤ 2 := by decide
  omega

private theorem mixedEdge_lengths_le (edges : List (ℕ × ℕ)) :
    (edges.map fun ends =>
      (mixedEdgeEncoding.encode
        (ends.1, (ends.2, 0))).length).sum ≤
      4 * (edges.map fun ends =>
        (oldEdgeEncoding.encode ends).length).sum := by
  induction edges with
  | nil => simp
  | cons ends edges ih =>
      simp only [List.map_cons, List.sum_cons]
      have h := mixedEdge_length_le ends
      omega

private theorem mixedList_length_le (edges : List (ℕ × ℕ)) :
    ((mixedEdgeEncoding.list).encode
      (edges.map fun ends => (ends.1, (ends.2, 0)))).length ≤
      4 * ((oldEdgeEncoding.list).encode edges).length := by
  simp only [PlanarHom.Complexity.BitEncoding.list,
    List.length_append, PlanarHom.Complexity.BitEncoding.frame_length,
    PlanarHom.Complexity.BitEncoding.frames_length,
    List.map_map, List.length_map, Function.comp_def]
  have h := mixedEdge_lengths_le edges
  omega

/-- The mixed code encoding of a graph code is at most 16 times as long as its graph code encoding. -/
theorem planarHomMixedCode_length_le_planarHom
    (g : GraphCode) :
    (PlanarHom.Complexity.MixedCode.encoding.encode
      g.toPlanarHomMixedCode).length ≤
      16 * (PlanarHom.Complexity.GraphCode.encoding.encode
        g.toPlanarHomCode).length := by
  let oldList := (oldEdgeEncoding.list.encode g.edges).length
  let mixedList := (mixedEdgeEncoding.list.encode
    (g.edges.map fun ends => (ends.1, (ends.2, 0)))).length
  let emptyList :=
    ((PlanarHom.Complexity.BitEncoding.nat.prod
      PlanarHom.Complexity.BitEncoding.nat).list.encode
        ([] : List (ℕ × ℕ))).length
  have hList : mixedList ≤ 4 * oldList :=
    mixedList_length_le g.edges
  have hEmpty : emptyList ≤ 5 := by
    decide
  have hOld :
      (PlanarHom.Complexity.GraphCode.encoding.encode
        g.toPlanarHomCode).length =
        2 * g.vertices + oldList + 1 := by
    simp [PlanarHom.Complexity.GraphCode.encoding,
      PlanarHom.Complexity.BitEncoding.retract,
      PlanarHom.Complexity.BitEncoding.prod_length,
      PlanarHom.Complexity.BitEncoding.unaryNat_length,
      GraphCode.toPlanarHomCode, oldList]
  have hMixed :
      (PlanarHom.Complexity.MixedCode.encoding.encode
        g.toPlanarHomMixedCode).length =
        2 * g.vertices + 2 * mixedList + emptyList + 2 := by
    simp only [PlanarHom.Complexity.MixedCode.encoding,
      PlanarHom.Complexity.BitEncoding.retract,
      PlanarHom.Complexity.BitEncoding.prod_length,
      PlanarHom.Complexity.BitEncoding.unaryNat_length,
      GraphCode.toPlanarHomMixedCode]
    change 2 * g.vertices + (2 * mixedList + emptyList + 1) + 1 =
      2 * g.vertices + 2 * mixedList + emptyList + 2
    omega
  rw [hOld, hMixed]
  omega

/-- The mixed code encoding is at most 64 times as long as the public graph encoding. -/
theorem planarHomMixedCode_length_le_public
    (g : GraphCode) :
    (PlanarHom.Complexity.MixedCode.encoding.encode
      g.toPlanarHomMixedCode).length ≤
      64 * (encodeGraphCode g).length := by
  have h₁ := planarHomMixedCode_length_le_planarHom g
  have h₂ := planarHomGraphCode_length_le g
  change (PlanarHom.Complexity.GraphCode.encoding.encode
    g.toPlanarHomCode).length ≤ 4 * (encodeGraphCode g).length at h₂
  omega

/-- The mixed code encoding of a plane graph input is at most 64 times as long as its input
    encoding. -/
theorem planeGraphInput_planarHomMixed_length_le
    (input : PlaneGraphInput) :
    (PlanarHom.Complexity.MixedCode.encoding.encode
      input.val.toPlanarHomMixedCode).length ≤
      64 * (encodePlaneGraphInput input).length :=
  planarHomMixedCode_length_le_public input.val

end PlanarCounting.Statement
