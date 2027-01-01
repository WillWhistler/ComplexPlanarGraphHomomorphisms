module

public import SymPlGH.Diagram.RawEncoding
public import SymPlGH.Encoding.IndexRemoval
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Indexes

/-!
# Raw vertex excision

This module defines vertex excision directly on unchecked natural-number
diagram tables.  It fixes the proof-free syntax used by later
raw/dependent correctness and parser proofs:

- flags, pairing, and circles are retained;
- the selected arity and port row are deleted;
- surviving vertex attachment tags are compressed by `compressOne`;
- flags at the selected vertex become new boundary flags, appended in the
  selected port-row order.

The constructor is total on malformed inputs.  Its selected port row
defaults to the empty list, and `List.idxOf` gives a fixed position even
when an inconsistent attachment names a flag absent from that row.
Semantic correctness, parser preservation, effectivity, encoded size, and
bit-machine time are separate modules.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Encoding.IndexRemoval

/-- Stable proof-free input format for raw vertex excision. -/
abbrev ExciseVertexInput := RawShapeCode × ℕ

/-- The selected raw ordered port row, defaulting to empty for an
out-of-range vertex request. -/
def vertexPortRow (code : RawShapeCode) (removedVertex : ℕ) :
    List ℕ :=
  code.portFlag.getD removedVertex []

/-- Transform one attachment entry during raw vertex excision.

The flag index is needed only when an attachment names the removed vertex:
its first occurrence in the selected ordered port row determines the new
appended boundary position. -/
def exciseAttachment
    (code : RawShapeCode) (removedVertex flag entry : ℕ) : ℕ :=
  if entry % 2 = 0 then
    if entry / 2 = removedVertex then
      2 * (code.boundaryCount +
        (code.vertexPortRow removedVertex).idxOf flag) + 1
    else
      2 * compressOne removedVertex (entry / 2)
  else
    entry

/-- Canonical raw-table excision of one named vertex. -/
def exciseVertex
    (code : RawShapeCode) (removedVertex : ℕ) : RawShapeCode :=
  let removedPorts := code.vertexPortRow removedVertex
  { flag_count := code.flag_count
    vertexCount := code.vertexCount - 1
    boundaryCount := code.boundaryCount + removedPorts.length
    attach :=
      code.attach.mapIdx
        (code.exciseAttachment removedVertex)
    pairing := code.pairing
    arity := eraseOne code.arity removedVertex
    portFlag := eraseOne code.portFlag removedVertex
    boundaryFlag := code.boundaryFlag ++ removedPorts
    circles := code.circles }

/-- Unary form of raw vertex excision on its stable external input type. -/
def exciseVertexFromInput
    (input : ExciseVertexInput) : RawShapeCode :=
  input.1.exciseVertex input.2

/-- Excising from an input excises the given vertex. -/
@[simp]
theorem exciseVertexFromInput_apply
    (code : RawShapeCode) (removedVertex : ℕ) :
    exciseVertexFromInput (code, removedVertex) =
      code.exciseVertex removedVertex :=
  rfl

/-- Raw vertex excision keeps the flag count. -/
@[simp]
theorem exciseVertex_flagCount
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).flag_count =
      code.flag_count :=
  rfl

/-- Raw vertex excision removes one vertex. -/
@[simp]
theorem exciseVertex_vertexCount
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).vertexCount =
      code.vertexCount - 1 :=
  rfl

/-- Raw vertex excision adds the length of the port row of the removed vertex to the boundary
    count. -/
@[simp]
theorem exciseVertex_boundaryCount
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).boundaryCount =
      code.boundaryCount +
        (code.vertexPortRow removedVertex).length :=
  rfl

/-- Raw vertex excision keeps the number of free circles. -/
@[simp]
theorem exciseVertex_circles
    (code : RawShapeCode) (removedVertex : ℕ) :
    (code.exciseVertex removedVertex).circles =
      code.circles :=
  rfl

end SymPlGH.Diagram.RawShapeCode
