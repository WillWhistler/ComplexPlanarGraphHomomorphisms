module

public import SymPlGH.Algorithm.Pfaffian.NumericOrbitIdentifierProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Costed vertex-orbit representatives from a numbered rotation table

The ordered-presentation writer needs one canonical starting dart per
rotation orbit. The finite orbit-scan TM2 gives the least
number in each orbit. Here a retained row computes all vertex IDs,
and a framed filter emits each least dart exactly once in source order.
The program consumes a framed rotation table, so its cost is paid by
the complete table rather than by an implicit finite quotient.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_numericMapVertexRepresentativesProgram := natBitEncoding
abbrev NumericMapVertexRepresentativesProgram.NL := listBitEncoding N_numericMapVertexRepresentativesProgram
open NumericMapVertexRepresentativesProgram
abbrev NumericMapVertexRepresentativesProgram.NN := prodBitEncoding N_numericMapVertexRepresentativesProgram N_numericMapVertexRepresentativesProgram

/-- Reuse the checked orbit scanner at one physically enumerated
rotation-table index. -/
noncomputable def numericVertexIndexedIdentifier :
    Program (List ℕ × (ℕ × ℕ)) ℕ
      (prodBitEncoding NL NN) N_numericMapVertexRepresentativesProgram := by
  let table : Program _ _ _ NL := projectFirst NL NN
  let indexed : Program _ _ _ NN := projectSecond NL NN
  let dart : Program _ _ _ N_numericMapVertexRepresentativesProgram :=
    (projectFirst N_numericMapVertexRepresentativesProgram N_numericMapVertexRepresentativesProgram).comp indexed
  exact numericOrbitIdentifierProgram.comp (table.fanout dart)

/-- The indexed identifier is the orbit identifier of the dart. -/
@[simp] theorem numericVertexIndexedIdentifier_run
    (table : List ℕ) (dart value : ℕ) :
    numericVertexIndexedIdentifier.run (table, (dart, value)) =
      numericOrbitIdentifierProgram.run (table, dart) :=
  rfl

/-- One canonical vertex-orbit number for every dart of the supplied
rotation table, in dart order. -/
noncomputable def numericVertexAllIdentifiers :
    Program (List ℕ) (List ℕ) NL NL := by
  let indexed : Program _ _ NL (listBitEncoding NN) :=
    enumerateFramedList N_numericMapVertexRepresentativesProgram
  exact (retainedWordRow numericVertexIndexedIdentifier).comp
    ((Program.identity NL).fanout indexed)

/-- The identifiers program computes the orbit identifier of every dart. -/
theorem numericVertexAllIdentifiers_run (table : List ℕ) :
    numericVertexAllIdentifiers.run table =
      table.mapIdx fun dart _ =>
        numericOrbitIdentifierProgram.run (table, dart) := by
  simp only [numericVertexAllIdentifiers, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    retainedWordRow_run, enumerateFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

/-- The identifiers program lists the vertex identifier of every dart. -/
theorem numericVertexAllIdentifiers_mapCode (code : MapCode) :
    numericVertexAllIdentifiers.run
        (numericSuccessorTable code.rotation) =
      List.ofFn (fun dart : Fin code.dartCount =>
        (permutationOrbitId code.rotation dart).val) := by
  rw [numericVertexAllIdentifiers_run, List.mapIdx_eq_ofFn]
  simp only [numericSuccessorTable_length]
  congr 1
  funext dart
  exact numericOrbitIdentifierProgram_permutation
    code.rotation dart

/-- The canonical orbit minimum appears once, at its own dart index. -/
noncomputable def numericVertexRepresentatives :
    Program (List ℕ) (List ℕ) NL NL := by
  let indexed : Program _ _ NL (listBitEncoding NN) :=
    (enumerateFramedList N_numericMapVertexRepresentativesProgram).comp numericVertexAllIdentifiers
  let selected : Program _ _ NL (listBitEncoding NN) :=
    (filterFramedList equal).comp indexed
  exact (mapFramedList (projectFirst N_numericMapVertexRepresentativesProgram N_numericMapVertexRepresentativesProgram)).comp selected

/-- The representatives are the darts that are their own orbit identifier. -/
theorem numericVertexRepresentatives_run (table : List ℕ) :
    numericVertexRepresentatives.run table =
      (((numericVertexAllIdentifiers.run table).mapIdx
        fun dart identifier => (dart, identifier)).filter
          (fun indexed => decide (indexed.1 = indexed.2))).map Prod.fst := by
  have hequal : equal.run =
      (fun indexed : ℕ × ℕ => decide (indexed.1 = indexed.2)) := by
    funext ⟨first, second⟩
    exact equal_run first second
  have hfirst : (projectFirst N_numericMapVertexRepresentativesProgram N_numericMapVertexRepresentativesProgram).run = (Prod.fst : ℕ × ℕ → ℕ) := by
    funext indexed
    rfl
  simp [numericVertexRepresentatives, hequal, hfirst]

/-- The representatives program lists the distinct vertex identifiers. -/
theorem numericVertexRepresentatives_mapCode (code : MapCode) :
    numericVertexRepresentatives.run
        (numericSuccessorTable code.rotation) =
      ((List.finRange code.dartCount).filter
        (fun dart => decide
          (dart.val = (permutationOrbitId code.rotation dart).val))).map
            Fin.val := by
  rw [numericVertexRepresentatives_run,
    numericVertexAllIdentifiers_mapCode]
  have hindexed :
      ((List.ofFn (fun dart : Fin code.dartCount =>
          (permutationOrbitId code.rotation dart).val)).mapIdx
            fun dart identifier => (dart, identifier)) =
        List.ofFn (fun dart : Fin code.dartCount =>
          (dart.val, (permutationOrbitId code.rotation dart).val)) := by
    simp [List.mapIdx_eq_ofFn]
  rw [hindexed, List.ofFn_eq_map]
  induction List.finRange code.dartCount with
  | nil => rfl
  | cons dart rest ih =>
      by_cases h : dart.val =
          (permutationOrbitId code.rotation dart).val
      · simp [List.filter, h, ih]
      · simp [List.filter, h, ih]

/-- Membership is exactly the fixed-point condition for one rotation
orbit minimum. -/
theorem mem_numericVertexRepresentatives_mapCode
    (code : MapCode) (value : ℕ) :
    value ∈ numericVertexRepresentatives.run
        (numericSuccessorTable code.rotation) ↔
      ∃ dart : Fin code.dartCount,
        dart.val = value ∧
        permutationOrbitId code.rotation dart = dart := by
  rw [numericVertexRepresentatives_mapCode]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange]
  constructor
  · rintro ⟨dart, ⟨_, hfixed⟩, hvalue⟩
    have heq : dart.val =
        (permutationOrbitId code.rotation dart).val := by
      simpa using hfixed
    exact ⟨dart, hvalue, Fin.ext heq.symm⟩
  · rintro ⟨dart, hvalue, hfixed⟩
    refine ⟨dart, ⟨trivial, ?_⟩, hvalue⟩
    simpa using (congrArg Fin.val hfixed).symm

/-- The machine emits no duplicate vertex seeds. -/
theorem numericVertexRepresentatives_nodup (code : MapCode) :
    (numericVertexRepresentatives.run
      (numericSuccessorTable code.rotation)).Nodup := by
  rw [numericVertexRepresentatives_mapCode]
  exact ((List.nodup_finRange code.dartCount).filter _).map
    Fin.val_injective

end SymPlGH.Source
