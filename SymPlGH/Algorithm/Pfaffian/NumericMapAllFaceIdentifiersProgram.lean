module

public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceIdentifierProgram

/-!
# All canonical face identifiers from numbered dart tables

The output has one numeric face identifier per physical dart, in dart order.
The retained-row machine runs the certified single-dart face identifier on
the indexed rotation table. Duplicate identifiers are intentional: they
record exactly which darts share a face, without requiring quotient objects
or a machine-level deduplication step.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Source

abbrev NumericMapAllFaceIdentifiersProgram.N := natBitEncoding
open NumericMapAllFaceIdentifiersProgram
abbrev NumericMapAllFaceIdentifiersProgram.natRow := listBitEncoding N
abbrev NumericMapAllFaceIdentifiersProgram.numericMapEncoding := prodBitEncoding natRow natRow
abbrev NumericMapAllFaceIdentifiersProgram.indexedNatEncoding := prodBitEncoding N N

/-- Run the numeric face identifier on the index of one enumerated dart. -/
noncomputable def numericMapIndexedFaceProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ)) ℕ
      (prodBitEncoding numericMapEncoding indexedNatEncoding) N := by
  let tables : Program _ _ _ numericMapEncoding :=
    projectFirst numericMapEncoding indexedNatEncoding
  let indexed : Program _ _ _ indexedNatEncoding :=
    projectSecond numericMapEncoding indexedNatEncoding
  let dart : Program _ _ _ N :=
    (projectFirst N N).comp indexed
  exact numericMapFaceIdentifierProgram.comp
    (tables.fanout dart)

/-- The indexed face program returns the face identifier of the dart. -/
@[simp] theorem numericMapIndexedFaceProgram_run
    (tables : List ℕ × List ℕ) (dart value : ℕ) :
    numericMapIndexedFaceProgram.run
        (tables, (dart, value)) =
      numericMapFaceIdentifierProgram.run
        (tables, dart) :=
  rfl

/-- Compute a face identifier for each entry of the rotation table. -/
noncomputable def numericMapAllFaceIdentifiersProgram :
    Program (List ℕ × List ℕ) (List ℕ)
      numericMapEncoding natRow := by
  let rotation : Program _ _ numericMapEncoding natRow :=
    projectFirst natRow natRow
  let indexed : Program _ _ numericMapEncoding
      (listBitEncoding indexedNatEncoding) :=
    (enumerateFramedList N).comp rotation
  exact (retainedWordRow numericMapIndexedFaceProgram).comp
    ((Program.identity numericMapEncoding).fanout indexed)

/-- Exact semantic list computed by the complete standard TM2 program. -/
theorem numericMapAllFaceIdentifiersProgram_run
    (tables : List ℕ × List ℕ) :
    numericMapAllFaceIdentifiersProgram.run tables =
      tables.1.mapIdx fun dart _ =>
        numericMapFaceIdentifierProgram.run
          (tables, dart) := by
  simp only [numericMapAllFaceIdentifiersProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, retainedWordRow_run,
    enumerateFramedList_run, projectFirst_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

/-- For a numbered combinatorial map, the output is exactly the list of
its proof-side canonical numeric face identifiers. -/
theorem numericMapAllFaceIdentifiersProgram_mapCode
    (code : MapCode) :
    numericMapAllFaceIdentifiersProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) =
      List.ofFn (fun dart : Fin code.dartCount =>
        (mapFaceId code dart).val) := by
  rw [numericMapAllFaceIdentifiersProgram_run,
    List.mapIdx_eq_ofFn]
  simp only [numericSuccessorTable_length]
  congr 1
  funext dart
  exact numericMapFaceIdentifierProgram_mapFaceId
    code dart

end SymPlGH.Algorithm.Pfaffian
