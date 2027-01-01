module

public import SymPlGH.Bridge.Numeric.NumericDirectedFirstArrivalCorrect
public import SymPlGH.Bridge.Numeric.NumericMapFaceFirstArrivalParent

/-!
# Costed first-arrival rank of an original numeric face

The machine builds the original dual crossing row from the two
complete successor tables. One marker per original dart pays for the
closure rounds, and the first successful membership test yields the
face's original dual distance from the selected root.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source

abbrev N_numericMapFaceFirstArrivalProgram := natBitEncoding
abbrev NumericMapFaceFirstArrivalProgram.Row := listBitEncoding N_numericMapFaceFirstArrivalProgram
open NumericMapFaceFirstArrivalProgram
abbrev NumericMapFaceFirstArrivalProgram.Tables := prodBitEncoding Row Row
abbrev First := prodBitEncoding Tables N_numericMapFaceFirstArrivalProgram
abbrev NumericMapFaceFirstArrivalProgram.Input := prodBitEncoding First N_numericMapFaceFirstArrivalProgram
abbrev NumericMapFaceFirstArrivalProgram.Edge := prodBitEncoding N_numericMapFaceFirstArrivalProgram N_numericMapFaceFirstArrivalProgram
abbrev NumericMapFaceFirstArrivalProgram.Edges := listBitEncoding Edge
abbrev NumericMapFaceFirstArrivalProgram.Source := prodBitEncoding (prodBitEncoding Edges N_numericMapFaceFirstArrivalProgram) N_numericMapFaceFirstArrivalProgram
abbrev NumericMapFaceFirstArrivalProgram.Markers := listBitEncoding unitBitEncoding

/-- Standard-TM2 first-arrival rank from complete numeric map tables,
root face ID, and target face ID. -/
noncomputable def numericMapFaceFirstArrivalProgram :
    Program (((List ℕ × List ℕ) × ℕ) × ℕ)
      ℕ Input N_numericMapFaceFirstArrivalProgram := by
  let first : Program _ _ Input First :=
    projectFirst First N_numericMapFaceFirstArrivalProgram
  let tables : Program _ _ Input Tables :=
    (projectFirst Tables N_numericMapFaceFirstArrivalProgram).comp first
  let start : Program _ _ Input N_numericMapFaceFirstArrivalProgram :=
    (projectSecond Tables N_numericMapFaceFirstArrivalProgram).comp first
  let target : Program _ _ Input N_numericMapFaceFirstArrivalProgram :=
    projectSecond First N_numericMapFaceFirstArrivalProgram
  let edges : Program _ _ Input Edges :=
    numericMapFaceCrossingRowsProgram.comp tables
  let source : Program _ _ Input Source :=
    (edges.fanout start).fanout target
  let rotation : Program _ _ Input Row :=
    (projectFirst Row Row).comp tables
  let markers : Program _ _ Input Markers :=
    numericMapReachMarkersProgram.comp rotation
  exact numericDirectedFirstArrivalProgram.comp
    (source.fanout markers)

@[simp] theorem numericMapFaceFirstArrivalProgram_run
    (rotation pairing : List ℕ) (start target : ℕ) :
    numericMapFaceFirstArrivalProgram.run
      (((rotation, pairing), start), target) =
      numericDirectedFirstArrivalProgram.run
        (((numericMapFaceCrossingRowsProgram.run
          (rotation, pairing), start), target),
          List.replicate rotation.length ()) := by
  simp [numericMapFaceFirstArrivalProgram]

/-- On every well-formed original map, the printed rank equals the
mathematical first-arrival rank used by the dual-face tree. -/
theorem numericMapFaceFirstArrivalProgram_mapCode
    (code : MapCode) (hwell : code.WellFormed)
    (root face : NumericFace code) :
    numericMapFaceFirstArrivalProgram.run
      (((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing), root.val.val),
        face.val.val) =
      numericMapFaceFirstArrival code hwell root face := by
  rw [numericMapFaceFirstArrivalProgram_run]
  unfold numericMapFaceFirstArrival
  apply numericDirectedFirstArrivalProgram_eq
  · exact numericMapFaceCrossingRowsProgram_valid code hwell
  · simp [numericSuccessorTable_length]

end SymPlGH.Bridge
