module

public import SymPlGH.Problem.Cyclic.CyclicTaggedInstances
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleSingleResidue
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Encoded closed cyclic instances

A tagged mark is written as a pair of finite indices. Both indices
survive encoding, and the graph and the two vertex orders are shared
with the local problem.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- Rows of cyclic marks: field indices with residues. -/
abbrev CyclicMarkRows (size period : ℕ) := List (List (Fin size × Fin period))

/-- A cyclic instance record: a plane input and its mark rows. -/
abbrev CyclicInstanceRecord (P : Presentation l r) (period : ℕ) :=
  PlaneInput × (CyclicMarkRows P.leftFields.length period × CyclicMarkRows P.rightFields.length period)

/-- The bit encoding of `Fin size × Fin period`. -/
abbrev cyclicMarkEntryBits (size period : ℕ) : BitEncoding (Fin size × Fin period) :=
  prodBitEncoding (finBitEncoding size) (finBitEncoding period)

/-- The bit encoding of `CyclicMarkRows size period`. -/
abbrev cyclicMarkRowsBits (size period : ℕ) : BitEncoding (CyclicMarkRows size period) :=
  listBitEncoding (listBitEncoding (cyclicMarkEntryBits size period))

/-- The bit encoding of `CyclicInstanceRecord P period`. -/
abbrev cyclicInstanceRecordBits (P : Presentation l r) (period : ℕ) :
    BitEncoding (CyclicInstanceRecord P period) :=
  prodBitEncoding publicInputBits
    (prodBitEncoding (cyclicMarkRowsBits P.leftFields.length period)
      (cyclicMarkRowsBits P.rightFields.length period))

namespace CyclicTaggedInput

/-- The complete tag record, in the public order on each shore. -/
def record (input : CyclicTaggedInput R period) : CyclicInstanceRecord P period :=
  (input.graph,(List.ofFn input.left,List.ofFn input.right))

/-- The tagged record encoding is injective. -/
theorem record_injective : Function.Injective (record (R := R) (period := period)) := by
  rintro ⟨g,left,right,_,_,_,_⟩ ⟨g',left',right',_,_,_,_⟩ same
  have graph : g = g' := congrArg Prod.fst same
  subst g'
  have leftRows : left = left' := List.ofFn_injective (congrArg (fun row => row.2.1) same)
  have rightRows : right = right' := List.ofFn_injective (congrArg (fun row => row.2.2) same)
  subst left'
  subst right'
  rfl

/-- The encoded instance includes every placement tag. -/
def bits (R : ResiduePalette P) (period : ℕ) : BitEncoding (CyclicTaggedInput R period) where
  encode input := (cyclicInstanceRecordBits P period).encode input.record
  decode word :=
    if h : ∃ input : CyclicTaggedInput R period,
        (cyclicInstanceRecordBits P period).encode input.record = word
    then some (Classical.choose h) else none
  decode_encode input := by
    have h : ∃ parsed : CyclicTaggedInput R period,
        (cyclicInstanceRecordBits P period).encode parsed.record =
          (cyclicInstanceRecordBits P period).encode input.record := ⟨input,rfl⟩
    rw [dite_eq_left h]
    exact congrArg some (record_injective
      ((cyclicInstanceRecordBits P period).encode_injective (Classical.choose_spec h)))

/-- The input encoding is already a framed tag record. -/
def recordProgram (R : ResiduePalette P) (period : ℕ) :
    Program (CyclicTaggedInput R period) (CyclicInstanceRecord P period)
      (bits R period) (cyclicInstanceRecordBits P period) :=
  Program.ofPolytime _ _ record
    (SymPlGH.Complexity.PolytimeComputable.transport_encoding record record
      (fun _ => rfl) (fun _ => rfl) (Program.identity (cyclicInstanceRecordBits P period)).polytime)

/-- The record program reads the record of a tagged cyclic input. -/
@[simp] theorem recordProgram_run (input : CyclicTaggedInput R period) :
    (recordProgram R period).run input = input.record := rfl

/-- Read all mark rows with their full tags, using the given edge table. -/
def value (input : CyclicTaggedInput R period) : P.field.K :=
  fieldedValue P input.fieldedInput

def eraseTagRowsProgram (size period : ℕ) :
    Program (CyclicMarkRows size period) MarkRows (cyclicMarkRowsBits size period)
      (listBitEncoding (listBitEncoding natBitEncoding)) :=
  mapFramedList (mapFramedList (ofFiniteDomain (cyclicMarkEntryBits size period)
    natBitEncoding (fun mark => mark.1.val)))

@[simp] theorem eraseTagRowsProgram_run (size period : ℕ) (rows : CyclicMarkRows size period) :
    (eraseTagRowsProgram size period).run rows = rows.map (List.map fun mark => mark.1.val) := by
  simp [eraseTagRowsProgram]

set_option backward.isDefEq.respectTransparency false in
/-- Erase tags in polynomial time and retain the local grade certificate. -/
def toLocalProgram (R : ResiduePalette P) (period : ℕ)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) :
    Program (CyclicTaggedInput R period) (ResidueInput R) (bits R period) (residueInputBits R) := by
  let raw := (((eraseTagRowsProgram P.leftFields.length period).parallel
    (eraseTagRowsProgram P.rightFields.length period)).mapSecond publicInputBits).comp
      (recordProgram R period)
  have read (input : CyclicTaggedInput R period) : raw.run input = input.fieldedInput.publicRecord := by
    simp only [raw,Program.comp_run,Program.mapSecond_run,recordProgram_run,record,
      Program.parallel_run,eraseTagRowsProgram_run,FieldedInput.publicRecord,fieldedInput,
      List.map_ofFn,List.map_map,Function.comp_def]
  let certified := raw.certifyOutput (predicate := FieldedRecordValid P)
    (fun input => read input ▸ input.fieldedInput.publicRecord_valid)
  let erased := ((certifiedRecordToFieldedProgram P).comp certified).transport
    fieldedInput (fun input => by
      change CertifiedFieldedRecord.toFieldedInput (certified.run input) = input.fieldedInput
      rw [show certified.run input = input.fieldedInput.certifiedRecord from Subtype.ext (read input)]
      exact input.fieldedInput.certifiedRecord_toFieldedInput)
  exact erased.certifyOutput (predicate := R.Law)
    (fun input => (input.localInput leftDivides rightDivides).property)

/-- The local program converts a tagged cyclic input to a local input. -/
@[simp] theorem toLocalProgram_run (input : CyclicTaggedInput R period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) :
    (toLocalProgram R period leftDivides rightDivides).run input =
      input.localInput leftDivides rightDivides := rfl

/-- A single tag-erased graph query evaluates any closed cyclic placement. -/
def toLocalFiniteQuery (R : ResiduePalette P) (period : ℕ)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) :
    StructuredFiniteQuery (bits R period) (residueInputBits R)
      (valueBitEncoding P.field.toValueCodecPresentation) (valueBitEncoding P.field.toValueCodecPresentation)
      (value (R := R) (period := period)) (residueValue R) :=
  (ProgramRecovery.ofParsimonious _ (source := value (R := R) (period := period)) (target := residueValue R)
    ⟨toLocalProgram R period leftDivides rightDivides,fun _ => rfl⟩).toStructuredFiniteQuery 0

end CyclicTaggedInput
end SymPlGH.TwoSorted
