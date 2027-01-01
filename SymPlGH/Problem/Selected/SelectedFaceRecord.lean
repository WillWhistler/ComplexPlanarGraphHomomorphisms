module

public import SymPlGH.Problem.MatchedRowWord
public import SymPlGH.Source.Map.MapNumericOrbitPortTour
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Reading a selected face as an ordered record

The successor of a dart on a face is its paired dart
followed by the vertex successor. The numeric tour keeps
that order, and the corresponding physical stencil is read
once at each visited dart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Source SymPlGH.Algorithm.Pfaffian
open PlanarCounting.Statement

abbrev N_selectedFaceRecord := natBitEncoding
abbrev LN_selectedFaceRecord := listBitEncoding N_selectedFaceRecord
abbrev SelectedFaceRecord.Tables := prodBitEncoding LN_selectedFaceRecord LN_selectedFaceRecord
open SelectedFaceRecord
abbrev SelectedFaceRecord.Pointed := prodBitEncoding Tables N_selectedFaceRecord

/-- A selected face source: the face rows, a selected face, and its letters. -/
abbrev SelectedFaceSource (Letter : Type) := ((List ℕ × List ℕ) × ℕ) × List Letter

/-- The bit encoding of `SelectedFaceSource Letter`. -/
abbrev selectedFaceSourceBits {Letter : Type} (letterBits : BitEncoding Letter) :
    BitEncoding (SelectedFaceSource Letter) :=
  prodBitEncoding Pointed (listBitEncoding letterBits)

def indexedRowEntry {A : Type} (bits : BitEncoding A) (fallback : A) :
    Program (List A × ℕ) A (prodBitEncoding (listBitEncoding bits) N_selectedFaceRecord) bits :=
  (selectFramedListGetD bits fallback).comp
    ((projectSecond (listBitEncoding bits) N_selectedFaceRecord).fanout (projectFirst (listBitEncoding bits) N_selectedFaceRecord))

@[simp] theorem indexedRowEntry_run {A : Type}
    (bits : BitEncoding A) (fallback : A) (row : List A) (i : ℕ) :
    (indexedRowEntry bits fallback).run (row, i) = row[i]?.getD fallback := by
  simp [indexedRowEntry]

/-- Compose the literal pairing table with the rotation table. -/
def faceSuccessorTableProgram : Program (List ℕ × List ℕ) (List ℕ) Tables LN_selectedFaceRecord :=
  retainedWordRow (indexedRowEntry N_selectedFaceRecord 0)

/-- Running `faceSuccessorTableProgram` on `(rotation, pairing)` returns `pairing.map fun i =>
    rotation[i]?.getD 0`. -/
@[simp] theorem faceSuccessorTableProgram_run (rotation pairing : List ℕ) :
    faceSuccessorTableProgram.run (rotation, pairing) = pairing.map fun i => rotation[i]?.getD 0 := by
  simp [faceSuccessorTableProgram]

/-- The face successor program computes the face successor table from the rotation and pairing
    tables. -/
theorem faceSuccessorTableProgram_mapCode (code : MapCode) :
    faceSuccessorTableProgram.run (numericSuccessorTable code.rotation, numericSuccessorTable code.pairing) =
      numericSuccessorTable code.faceRotation := by
  rw [faceSuccessorTableProgram_run]
  change ((List.ofFn fun d => (code.pairing d).val).map fun i =>
    (numericSuccessorTable code.rotation)[i]?.getD 0) = _
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext d
  exact numericSuccessorTable_getD code.rotation (code.pairing d)

variable {Letter : Type}

/-- The stencil word on the chosen face, beginning at the
declared dart in the face orbit. -/
def selectedFaceWord (code : MapCode) (plane : code.IsPlane) (start : Fin code.dartCount)
    (atDart : Fin code.dartCount → Letter) : List Letter :=
  (MapCode.orbitPortList (code.facePermutation plane.1) start).map atDart

/-- Print the stencil word by a numeric face tour and an
order-preserving read of the supplied physical stencil rows. -/
def selectedFaceWordProgram (letterBits : BitEncoding Letter) (fallback : Letter) :
    Program (SelectedFaceSource Letter) (List Letter) (selectedFaceSourceBits letterBits)
      (listBitEncoding letterBits) := by
  let B := listBitEncoding letterBits
  let pointed := projectFirst Pointed B
  let row := projectSecond Pointed B
  let tables := (projectFirst Tables N_selectedFaceRecord).comp pointed
  let seed := (projectSecond Tables N_selectedFaceRecord).comp pointed
  let tour := numericOrbitTourProgram.comp ((faceSuccessorTableProgram.comp tables).fanout seed)
  exact (retainedWordRow (indexedRowEntry letterBits fallback)).comp (row.fanout tour)

variable {Label D : Type} [Fintype D] [DecidableEq D] [Fintype Letter] {width : ℕ}
variable (F : ExactFieldPresentation) (letterBits : BitEncoding Letter) (fallback : Letter)
  (chart : (Label → Matrix D D F.K) ≃ₗ[F.K] (Fin width → F.K))
  (letter : Letter → Label → Matrix D D F.K)
  (root : (Fin width → F.K) →ₗ[F.K] F.K)

end SymPlGH.Record
