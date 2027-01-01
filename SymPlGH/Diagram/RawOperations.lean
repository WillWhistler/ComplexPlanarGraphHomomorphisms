module

public import SymPlGH.Diagram.CodeOperations
public import SymPlGH.Diagram.Parse
public import SymPlGH.Diagram.RawDisjoint

/-!
# Raw disjoint-union correctness

`SymPlGH.Diagram.RawDisjoint` defines canonical natural-number-table disjoint
union and fixes its concatenation order. This module proves that the raw
operation is exactly the serialisation of dependent `ShapeCode` disjoint
union and preserves both parser validation stages.

The semantic disjoint-union theorem is proved for `HalfEdge` in
`SymPlGH.Diagram.Disjoint`; proof-level effectivity is proved in
`SymPlGH.Diagram.Computability`. Tensor denotation and bit-machine complexity
remain separate bridges.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

/-- Initial-segment inclusions do not change the numeric attachment code. -/
@[simp]
theorem attachmentCode_map_castAdd
    {firstVertices secondVertices firstBoundary secondBoundary : ℕ}
    (attachment :
      Fin firstVertices ⊕ Fin firstBoundary) :
    attachmentCode
        (attachment.map
          (Fin.castAdd secondVertices)
          (Fin.castAdd secondBoundary)) =
      attachmentCode attachment := by
  cases attachment <;> rfl

/-- Following-segment inclusions apply exactly the raw vertex/boundary
offset operation to the numeric attachment code. -/
@[simp]
theorem attachmentCode_map_natAdd
    {firstVertices secondVertices firstBoundary secondBoundary : ℕ}
    (attachment :
      Fin secondVertices ⊕ Fin secondBoundary) :
    attachmentCode
        (attachment.map
          (Fin.natAdd firstVertices)
          (Fin.natAdd firstBoundary)) =
      shiftAttachment firstVertices firstBoundary
        (attachmentCode attachment) := by
  cases attachment <;>
    simp [attachmentCode, shiftAttachment] <;>
    omega

private theorem ofFn_addCases {α : Type*} {left right : ℕ}
    (first : Fin left → α) (second : Fin right → α) :
    List.ofFn (Fin.addCases first second) =
      List.ofFn first ++ List.ofFn second := by
  simpa [Fin.append] using
    (List.ofFn_fin_append first second)

/-- Serialisation commutes exactly with canonical typed disjoint union.

This is an equality of external raw tables, not merely an equality after
parsing or denotation.  It is therefore suitable for auditing the concrete
syntax emitted by later reduction constructors. -/
theorem ofShapeCode_disjointUnion
    (first second : ShapeCode) :
    ofShapeCode (first.disjointUnion second) =
      (ofShapeCode first).disjointUnion (ofShapeCode second) := by
  unfold ofShapeCode disjointUnion
  simp only [ShapeCode.disjointUnion_flagCount,
    ShapeCode.disjointUnion_vertexCount,
    ShapeCode.disjointUnion_boundaryCount]
  congr 1
  · rw [ofFn_addCases, List.map_append]
    simp [List.map_ofFn,
      Function.comp_def]
  · rw [ofFn_addCases, List.map_append]
    simp [List.map_ofFn,
      Function.comp_def, Nat.add_comm]
  · exact ofFn_addCases first.arity second.arity
  · rw [Encoding.Table.ofFn_addSegments]
    apply congrArg₂ (· ++ ·)
    · congr 1
      funext vertex
      exact
        ShapeCode.disjointUnion_portFlag_left_row
          first second vertex
    · rw [List.map_ofFn]
      congr 1
      funext vertex
      exact
        ShapeCode.disjointUnion_portFlag_right_row
          first second vertex
  · rw [ofFn_addCases, List.map_append]
    simp [List.map_ofFn,
      Function.comp_def, Nat.add_comm]

end SymPlGH.Diagram.RawShapeCode
