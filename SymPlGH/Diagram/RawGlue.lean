module

public import SymPlGH.Diagram.RawEncoding
public import SymPlGH.Encoding.IndexRemoval
public import Mathlib.Data.List.GetD

/-!
# Raw pair gluing

This module defines pair gluing directly on unchecked natural-number diagram
tables.  It fixes the concrete syntax which later correctness and effectivity
modules must audit:

- the two named boundary rows and their two boundary flags are deleted in
  increasing survivor order;
- surviving boundary and flag indices are compressed by
  `IndexRemoval.compressTwo`;
- distinct incident edges are rewired through their far endpoints;
- an edge directly joining the removed boundary flags becomes one free
  circle.

The constructor is total on malformed inputs by using zero as the default for
out-of-range table lookup.  The theorems in this file assert only exact
structural growth under explicit first-stage bounds and distinctness
hypotheses.  Parser preservation, semantic correctness, proof-level
effectivity, and bit-machine time belong to separate modules.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Encoding.IndexRemoval

/-- Stable proof-free input format for raw pair gluing: a raw diagram and
the ordered pair of boundary positions to glue. -/
abbrev GluePairInput := RawShapeCode × (ℕ × ℕ)

/-- Raw flag index stored at a boundary position, defaulting to zero on a
malformed out-of-range request. -/
def boundaryFlagIndex (code : RawShapeCode) (boundary : ℕ) : ℕ :=
  code.boundaryFlag.getD boundary 0

/-- Raw partner index stored at a flag position, defaulting to zero on a
malformed out-of-range request. -/
def partnerIndex (code : RawShapeCode) (flag : ℕ) : ℕ :=
  code.pairing.getD flag 0

/-- Reindex one raw attachment after deleting two boundary positions.
Vertex tags are unchanged; odd boundary tags are compressed. -/
def compressBoundaryAttachment
    (firstBoundary secondBoundary entry : ℕ) : ℕ :=
  if entry % 2 = 0 then
    entry
  else
    2 * compressTwo firstBoundary secondBoundary (entry / 2) + 1

/-- Boundary-tag compression never increases its raw natural-number
payload, including on malformed attachment codes. -/
theorem compressBoundaryAttachment_le
    (firstBoundary secondBoundary entry : ℕ) :
    compressBoundaryAttachment
        firstBoundary secondBoundary entry ≤ entry := by
  unfold compressBoundaryAttachment
  split
  · exact Nat.le_refl _
  · have hmod : entry % 2 = 1 := by omega
    have hdecomp := Nat.mod_add_div entry 2
    have hcompress :
        compressTwo firstBoundary secondBoundary (entry / 2) ≤
          entry / 2 :=
      compressTwo_le _ _ _
    omega

/-- Rewire one old partner index through the far endpoints of the two
removed boundary edges. -/
def rewirePartner
    (firstFlag secondFlag firstFar secondFar partner : ℕ) : ℕ :=
  if partner = firstFlag then
    secondFar
  else if partner = secondFlag then
    firstFar
  else
    partner

/-- Canonical raw-table pair gluing at two named boundary positions. -/
def gluePair
    (code : RawShapeCode)
    (firstBoundary secondBoundary : ℕ) : RawShapeCode :=
  let firstFlag := code.boundaryFlagIndex firstBoundary
  let secondFlag := code.boundaryFlagIndex secondBoundary
  let firstFar := code.partnerIndex firstFlag
  let secondFar := code.partnerIndex secondFlag
  { flag_count := code.flag_count - 2
    vertexCount := code.vertexCount
    boundaryCount := code.boundaryCount - 2
    attach :=
      (eraseTwo code.attach firstFlag secondFlag).map
        (compressBoundaryAttachment firstBoundary secondBoundary)
    pairing :=
      (eraseTwo
          (code.pairing.map
            (rewirePartner firstFlag secondFlag firstFar secondFar))
          firstFlag secondFlag).map
        (compressTwo firstFlag secondFlag)
    arity := code.arity
    portFlag :=
      code.portFlag.map
        (List.map (compressTwo firstFlag secondFlag))
    boundaryFlag :=
      (eraseTwo code.boundaryFlag firstBoundary secondBoundary).map
        (compressTwo firstFlag secondFlag)
    circles :=
      if firstFar = secondFlag then code.circles + 1
      else code.circles }

/-- Unary form of canonical raw pair gluing on its stable external input
type.  Effectivity and representation-size theorems use this exact function,
so their endpoints cannot silently disagree about argument order. -/
def gluePairFromInput (input : GluePairInput) : RawShapeCode :=
  input.1.gluePair input.2.1 input.2.2

/-- Gluing from an input glues the given boundary ports. -/
@[simp]
theorem gluePairFromInput_apply
    (code : RawShapeCode) (firstBoundary secondBoundary : ℕ) :
    gluePairFromInput
        (code, (firstBoundary, secondBoundary)) =
      code.gluePair firstBoundary secondBoundary :=
  rfl

/-- Raw pair gluing removes two flags. -/
@[simp]
theorem gluePair_flagCount
    (code : RawShapeCode) (firstBoundary secondBoundary : ℕ) :
    (code.gluePair firstBoundary secondBoundary).flag_count =
      code.flag_count - 2 :=
  rfl

/-- Raw pair gluing keeps the vertex count. -/
@[simp]
theorem gluePair_vertexCount
    (code : RawShapeCode) (firstBoundary secondBoundary : ℕ) :
    (code.gluePair firstBoundary secondBoundary).vertexCount =
      code.vertexCount :=
  rfl

/-- Raw pair gluing removes two boundary flags. -/
@[simp]
theorem gluePair_boundaryCount
    (code : RawShapeCode) (firstBoundary secondBoundary : ℕ) :
    (code.gluePair firstBoundary secondBoundary).boundaryCount =
      code.boundaryCount - 2 :=
  rfl

end SymPlGH.Diagram.RawShapeCode
