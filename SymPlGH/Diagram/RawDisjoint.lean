module

public import SymPlGH.Diagram.RawEncoding

/-!
# Raw diagram disjoint union

This module defines canonical disjoint union directly on unchecked
natural-number half-edge tables. Concatenation order is fixed uniformly:
all flags, vertices, and boundary positions of the first operand precede
those of the second. It also proves the operation's exact structural-size
equations.

Parser preservation, dependent-code correspondence, semantic denotation,
proof-level effectivity, and bit-machine bounds are deliberately separate
audit obligations.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

/-- Stable proof-free input format for raw diagram disjoint union. -/
abbrev DisjointUnionInput :=
  RawShapeCode × RawShapeCode

/-- Shift one attachment entry into a disjoint-union table. Vertex tags are
shifted by the vertex offset and boundary tags by the boundary offset. -/
def shiftAttachment (vertexOffset boundaryOffset entry : ℕ) : ℕ :=
  if entry % 2 = 0 then
    entry + 2 * vertexOffset
  else
    entry + 2 * boundaryOffset

/-- Canonical raw-table disjoint union.

The first operand occupies every initial index segment; second-operand flag,
vertex, and boundary indices are shifted into the following segments. -/
def disjointUnion (first second : RawShapeCode) : RawShapeCode where
  flag_count := first.flag_count + second.flag_count
  vertexCount := first.vertexCount + second.vertexCount
  boundaryCount := first.boundaryCount + second.boundaryCount
  attach :=
    first.attach ++
      second.attach.map
        (shiftAttachment first.vertexCount first.boundaryCount)
  pairing :=
    first.pairing ++ second.pairing.map (· + first.flag_count)
  arity := first.arity ++ second.arity
  portFlag :=
    first.portFlag ++
      second.portFlag.map (List.map (· + first.flag_count))
  boundaryFlag :=
    first.boundaryFlag ++
      second.boundaryFlag.map (· + first.flag_count)
  circles := first.circles + second.circles

/-- Unary form of raw disjoint union on its stable external input type. -/
def disjointUnionFromInput
    (input : DisjointUnionInput) :
    RawShapeCode :=
  input.1.disjointUnion input.2

/-- The disjoint union applied to an input pair is the disjoint union of its two codes. -/
@[simp]
theorem disjointUnionFromInput_apply
    (first second : RawShapeCode) :
    disjointUnionFromInput (first, second) =
      first.disjointUnion second :=
  rfl

/-- A raw disjoint union has the sum of the flag counts. -/
@[simp]
theorem disjointUnion_flagCount (first second : RawShapeCode) :
    (first.disjointUnion second).flag_count =
      first.flag_count + second.flag_count :=
  rfl

/-- A raw disjoint union has the sum of the vertex counts. -/
@[simp]
theorem disjointUnion_vertexCount (first second : RawShapeCode) :
    (first.disjointUnion second).vertexCount =
      first.vertexCount + second.vertexCount :=
  rfl

/-- A raw disjoint union has the sum of the boundary counts. -/
@[simp]
theorem disjointUnion_boundaryCount (first second : RawShapeCode) :
    (first.disjointUnion second).boundaryCount =
      first.boundaryCount + second.boundaryCount :=
  rfl

/-- A raw disjoint union has the sum of the free circles. -/
@[simp]
theorem disjointUnion_circles (first second : RawShapeCode) :
    (first.disjointUnion second).circles =
      first.circles + second.circles :=
  rfl

/-- Disjoint union introduces no table entries beyond the four scalar
headers shared by the result. -/
theorem disjointUnion_itemCount (first second : RawShapeCode) :
    (first.disjointUnion second).itemCount + 4 =
      first.itemCount + second.itemCount := by
  simp [disjointUnion, itemCount, List.map_append, List.sum_append,
    Function.comp_def]
  rw [show (fun row : List ℕ => row.length) = List.length from rfl]
  omega

end SymPlGH.Diagram.RawShapeCode
