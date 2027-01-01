module

public import SymPlGH.Algorithm.Pfaffian.NumericMapAllFaceIdentifiersProgram
public import SymPlGH.Bridge.Map.MapNumericFaceCrossingTree
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Costed numeric face-crossing rows

For every dart of a finite map, print the identifier of the face before
it and the identifier of the face after its paired dart. The complete
rotation and pairing tables are the input and pay for every output row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source

abbrev N_numericMapFaceCrossingRowsProgram := natBitEncoding
abbrev NumericMapFaceCrossingRowsProgram.Row := listBitEncoding N_numericMapFaceCrossingRowsProgram
open NumericMapFaceCrossingRowsProgram
abbrev NumericMapFaceCrossingRowsProgram.Tables := prodBitEncoding Row Row
abbrev NumericMapFaceCrossingRowsProgram.Edge := prodBitEncoding N_numericMapFaceCrossingRowsProgram N_numericMapFaceCrossingRowsProgram

/-- One ordered pair of numeric face IDs for each physical dart. -/
noncomputable def numericMapFaceCrossingRowsProgram :
    Program (List ℕ × List ℕ) (List (ℕ × ℕ))
      Tables (listBitEncoding Edge) := by
  let faces : Program _ _ Tables Row :=
    numericMapAllFaceIdentifiersProgram
  let pairing : Program _ _ Tables Row :=
    projectSecond Row Row
  let pairedFaces : Program _ _ Tables Row :=
    (gatherFramedList N_numericMapFaceCrossingRowsProgram 0).comp (faces.fanout pairing)
  exact (zipFramedListsWithDefault N_numericMapFaceCrossingRowsProgram N_numericMapFaceCrossingRowsProgram 0).comp
    (faces.fanout pairedFaces)

/-- The face crossing rows program pairs the face identifiers across each edge. -/
@[simp] theorem numericMapFaceCrossingRowsProgram_run
    (rotation pairing : List ℕ) :
    numericMapFaceCrossingRowsProgram.run (rotation, pairing) =
      (numericMapAllFaceIdentifiersProgram.run
        (rotation, pairing)).mapIdx fun dart before =>
          (before,
            (pairing[dart]?.map fun index =>
              (numericMapAllFaceIdentifiersProgram.run
                (rotation, pairing))[index]?.getD 0).getD 0) := by
  simp [numericMapFaceCrossingRowsProgram,
    zipFramedListsWithDefault_run, gatherFramedList_run]

/-- On valid map tables, row `dart` records exactly the two faces
separated by that dart's edge. -/
theorem numericMapFaceCrossingRowsProgram_mapCode
    (code : MapCode) (hwell : code.WellFormed) :
    numericMapFaceCrossingRowsProgram.run
      (numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing) =
      List.ofFn (fun dart : Fin code.dartCount =>
        ((numericFaceBefore code hwell dart).val.val,
          (numericFaceAfter code hwell dart).val.val)) := by
  rw [numericMapFaceCrossingRowsProgram_run,
    numericMapAllFaceIdentifiersProgram_mapCode,
    List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  congr 1
  funext dart
  simp [numericFaceBefore, numericFaceAfter,
    numericFaceOfDart, numericSuccessorTable]

/-- The printed numeric edge relation is precisely physical crossing
of the two canonical original faces. -/
theorem numericMapFaceCrossingRowsProgram_mem_iff
    (code : MapCode) (hwell : code.WellFormed)
    (first second : NumericFace code) :
    (first.val.val, second.val.val) ∈
      numericMapFaceCrossingRowsProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) ↔
      NumericFaceCrossing code hwell first second := by
  rw [numericMapFaceCrossingRowsProgram_mapCode code hwell]
  constructor
  · intro hmem
    obtain ⟨dart, hpair⟩ := List.mem_ofFn.mp hmem
    refine ⟨dart, ?_, ?_⟩
    · apply Subtype.ext
      apply Fin.ext
      exact congrArg Prod.fst hpair
    · apply Subtype.ext
      apply Fin.ext
      exact congrArg Prod.snd hpair
  · rintro ⟨dart, hfirst, hsecond⟩
    apply List.mem_ofFn.mpr
    refine ⟨dart, ?_⟩
    simp [hfirst, hsecond]

end SymPlGH.Bridge
