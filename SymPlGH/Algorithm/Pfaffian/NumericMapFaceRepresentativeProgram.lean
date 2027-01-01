module

public import SymPlGH.Algorithm.Pfaffian.NumericMapAllFaceIdentifiersProgram
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Polynomial-time list of canonical numeric faces

For each numbered dart, compute its orbit minimum. A dart is the unique
canonical representative of its face exactly when its own index equals
that minimum. Framed enumeration and filtering produce the representative
list directly from the two map tables, with one entry per face.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Source

abbrev NumericMapFaceRepresentativeProgram.N := natBitEncoding
open NumericMapFaceRepresentativeProgram
abbrev NumericMapFaceRepresentativeProgram.natRow := listBitEncoding N
abbrev NumericMapFaceRepresentativeProgram.numericMapEncoding := prodBitEncoding natRow natRow
abbrev NumericMapFaceRepresentativeProgram.indexedNatEncoding := prodBitEncoding N N

/-- Semantic list of canonical face numbers obtained from a two-table
numeric map. -/
noncomputable def numericMapFaceRepresentatives
    (tables : List ℕ × List ℕ) : List ℕ :=
  (((numericMapAllFaceIdentifiersProgram.run tables).mapIdx
      fun dart face => (dart, face)).filter
        (fun indexed => decide (indexed.1 = indexed.2))).map
          Prod.fst

/-- Filter enumerated darts to those whose index equals their computed
face identifier, then retain only the index. -/
noncomputable def numericMapFaceRepresentativeProgram :
    Program (List ℕ × List ℕ) (List ℕ)
      numericMapEncoding natRow := by
  let identifiers := numericMapAllFaceIdentifiersProgram
  let indexed : Program _ _ numericMapEncoding
      (listBitEncoding indexedNatEncoding) :=
    (enumerateFramedList N).comp identifiers
  let representatives : Program _ _ numericMapEncoding
      (listBitEncoding indexedNatEncoding) :=
    (filterFramedList equal).comp indexed
  exact (mapFramedList (projectFirst N N)).comp
    representatives

/-- The face representative program lists the face representatives of the map. -/
@[simp] theorem numericMapFaceRepresentativeProgram_run
    (tables : List ℕ × List ℕ) :
    numericMapFaceRepresentativeProgram.run tables =
      numericMapFaceRepresentatives tables := by
  have hequal :
      equal.run =
        (fun indexed : ℕ × ℕ =>
          decide (indexed.1 = indexed.2)) := by
    funext ⟨first, second⟩
    exact equal_run first second
  have hfirst :
      (projectFirst N N).run =
        (Prod.fst : ℕ × ℕ → ℕ) := by
    funext indexed
    rfl
  simp [numericMapFaceRepresentativeProgram,
    numericMapFaceRepresentatives,
    hequal, hfirst]

/-- For a mathematical combinatorial map, the certified output contains
exactly those numbered darts fixed by its canonical face-ID operation. -/
theorem numericMapFaceRepresentativeProgram_mapCode
    (code : MapCode) :
    numericMapFaceRepresentativeProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) =
      (((List.ofFn (fun dart : Fin code.dartCount =>
          (mapFaceId code dart).val)).mapIdx
          fun dart face => (dart, face)).filter
            (fun indexed =>
              decide (indexed.1 = indexed.2))).map Prod.fst := by
  rw [numericMapFaceRepresentativeProgram_run]
  simp only [numericMapFaceRepresentatives,
    numericMapAllFaceIdentifiersProgram_mapCode]

/-- The output numbers are exactly the fixed points of the canonical
face-ID operation, so every face occurs once in dart order. -/
theorem mem_numericMapFaceRepresentativeProgram_mapCode
    (code : MapCode) (value : ℕ) :
    value ∈ numericMapFaceRepresentativeProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) ↔
      ∃ dart : Fin code.dartCount,
        dart.val = value ∧ mapFaceId code dart = dart := by
  rw [numericMapFaceRepresentativeProgram_mapCode,
    show ((List.ofFn (fun dart : Fin code.dartCount =>
        (mapFaceId code dart).val)).mapIdx
          fun dart face => (dart, face)) =
      List.ofFn (fun dart : Fin code.dartCount =>
        (dart.val, (mapFaceId code dart).val)) by
      simp [List.mapIdx_eq_ofFn]]
  simp only [List.mem_map, List.mem_filter, List.mem_ofFn]
  constructor
  · rintro ⟨entry, ⟨⟨dart, hentry⟩, hfixed⟩, hvalue⟩
    cases hentry
    have heq : dart.val = (mapFaceId code dart).val := by
      simpa using hfixed
    exact ⟨dart, hvalue, Fin.ext heq.symm⟩
  · rintro ⟨dart, hvalue, hfixed⟩
    refine ⟨(dart.val, (mapFaceId code dart).val), ?_, ?_⟩
    · refine ⟨⟨dart, rfl⟩, ?_⟩
      simpa using (congrArg Fin.val hfixed).symm
    · exact hvalue

/-- Every proof-side numeric face occurs in the encoded representative
list under its own dart number. -/
theorem numericFace_mem_representatives
    (code : MapCode) (face : NumericFace code) :
    face.val.val ∈ numericMapFaceRepresentativeProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) := by
  apply (mem_numericMapFaceRepresentativeProgram_mapCode
    code face.val.val).mpr
  exact ⟨face.val, rfl, face.property⟩

/-- The representative list is the ordered filter of all finite dart
numbers by the fixed-point test. -/
theorem numericMapFaceRepresentativeProgram_mapCode_eq_finRange
    (code : MapCode) :
    numericMapFaceRepresentativeProgram.run
        (numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing) =
      ((List.finRange code.dartCount).filter
        (fun dart =>
          decide (dart.val = (mapFaceId code dart).val))).map
            Fin.val := by
  have hindexed :
      ((List.ofFn (fun dart : Fin code.dartCount =>
          (mapFaceId code dart).val)).mapIdx
          fun dart face => (dart, face)) =
      List.ofFn (fun dart : Fin code.dartCount =>
        (dart.val, (mapFaceId code dart).val)) := by
    simp [List.mapIdx_eq_ofFn]
  have hlist (items : List (Fin code.dartCount)) :
      (((items.map fun dart =>
          (dart.val, (mapFaceId code dart).val)).filter
          (fun indexed =>
            decide (indexed.1 = indexed.2))).map Prod.fst) =
        ((items.filter fun dart =>
          decide (dart.val = (mapFaceId code dart).val)).map
            Fin.val) := by
    induction items with
    | nil => rfl
    | cons dart rest ih =>
        by_cases h : dart.val = (mapFaceId code dart).val
        · simp [List.filter, h, ih]
        · simp [List.filter, h, ih]
  rw [numericMapFaceRepresentativeProgram_mapCode,
    hindexed, List.ofFn_eq_map]
  exact hlist (List.finRange code.dartCount)

end SymPlGH.Algorithm.Pfaffian
