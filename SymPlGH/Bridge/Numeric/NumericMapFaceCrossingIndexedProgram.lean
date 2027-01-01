module

public import SymPlGH.Bridge.Numeric.NumericMapFaceCrossingRowsProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Dart witnesses for the printed face-crossing graph

The face-crossing row has one entry per original dart. Enumerating it
retains that physical dart number beside the two incident face IDs,
so a rooted-tree construction can record an actual parent crossing.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source

abbrev N_numericMapFaceCrossingIndexedProgram := natBitEncoding
abbrev NumericMapFaceCrossingIndexedProgram.Row := listBitEncoding N_numericMapFaceCrossingIndexedProgram
open NumericMapFaceCrossingIndexedProgram
abbrev NumericMapFaceCrossingIndexedProgram.Tables := prodBitEncoding Row Row
abbrev NumericMapFaceCrossingIndexedProgram.Edge := prodBitEncoding N_numericMapFaceCrossingIndexedProgram N_numericMapFaceCrossingIndexedProgram
abbrev IndexedEdge := prodBitEncoding N_numericMapFaceCrossingIndexedProgram Edge

/-- The numeric crossing edges with their actual original dart IDs. -/
noncomputable def numericMapFaceCrossingIndexedProgram :
    Program (List ℕ × List ℕ)
      (List (ℕ × (ℕ × ℕ))) Tables
      (listBitEncoding IndexedEdge) :=
  (enumerateFramedList Edge).comp numericMapFaceCrossingRowsProgram

/-- The indexed face crossing program pairs each face crossing row with its dart index. -/
@[simp] theorem numericMapFaceCrossingIndexedProgram_run
    (rotation pairing : List ℕ) :
    numericMapFaceCrossingIndexedProgram.run (rotation, pairing) =
      (numericMapFaceCrossingRowsProgram.run
        (rotation, pairing)).mapIdx fun dart edge =>
          (dart, edge) := by
  simp [numericMapFaceCrossingIndexedProgram,
    enumerateFramedList_run]

/-- Each printed dart ID witnesses exactly its oriented crossing of
two original numeric faces. -/
theorem numericMapFaceCrossingIndexedProgram_mapCode
    (code : MapCode) (hwell : code.WellFormed) :
    numericMapFaceCrossingIndexedProgram.run
      (numericSuccessorTable code.rotation,
        numericSuccessorTable code.pairing) =
      List.ofFn (fun dart : Fin code.dartCount =>
        (dart.val,
          ((numericFaceBefore code hwell dart).val.val,
            (numericFaceAfter code hwell dart).val.val))) := by
  rw [numericMapFaceCrossingIndexedProgram_run,
    numericMapFaceCrossingRowsProgram_mapCode code hwell,
    List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  congr 1
  funext dart
  simp

/-- For a well-formed map, `(dartId, (before, after))` is an indexed face crossing exactly when
    some dart with that index has faces `before` and `after` before and after it. -/
theorem numericMapFaceCrossingIndexedProgram_mem_iff
    (code : MapCode) (hwell : code.WellFormed)
    (dartId before after : ℕ) :
    (dartId, (before, after)) ∈
      numericMapFaceCrossingIndexedProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) ↔
      ∃ dart : Fin code.dartCount,
        dart.val = dartId ∧
          (numericFaceBefore code hwell dart).val.val = before ∧
          (numericFaceAfter code hwell dart).val.val = after := by
  rw [numericMapFaceCrossingIndexedProgram_mapCode code hwell]
  constructor
  · intro hmem
    obtain ⟨dart, hentry⟩ := List.mem_ofFn.mp hmem
    exact ⟨dart, congrArg Prod.fst hentry,
      congrArg (fun entry => entry.2.1) hentry,
      congrArg (fun entry => entry.2.2) hentry⟩
  · rintro ⟨dart, hdart, hbefore, hafter⟩
    apply List.mem_ofFn.mpr
    refine ⟨dart, ?_⟩
    simp [hdart, hbefore, hafter]

end SymPlGH.Bridge
