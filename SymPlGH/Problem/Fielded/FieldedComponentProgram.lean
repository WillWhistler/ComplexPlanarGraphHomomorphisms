module

public import SymPlGH.Problem.Fielded.FieldedComponentWriter
public import SymPlGH.Problem.Fielded.FieldedNumberedComponents
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall

/-!
# The paid list of marked connected components and isolated inputs

The emitted numeric component records determine the public encodings.
Residue, degree, plane-map and incidence certificates add no bits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

def FieldedComponentProgram.conditionalConnected (R : ResiduePalette P) (input : FieldedEvenInput R) : Prop :=
  ∀ used : 0 < input.val.graph.val.edges.length, FieldedEvenConnectedLaw R ⟨input,used⟩
open FieldedComponentProgram

/-- The output of the component splitter is ready for the
checkerboard scheduler as soon as it has an edge. -/
abbrev FieldedComponentInput (R : ResiduePalette P) := {input : FieldedEvenInput R // conditionalConnected R input}

/-- The bit encoding of `FieldedComponentInput R`. -/
abbrev fieldedComponentInputBits (R : ResiduePalette P) : BitEncoding (FieldedComponentInput R) :=
  BitEncoding.restrict (fieldedEvenInputBits R) (conditionalConnected R)

/-- The typed marked component at a printed part address. -/
def fieldedNumberedComponent (R : ResiduePalette P) (input : FieldedEvenInput R)
    (i : Fin input.val.graph.completionComponentParts.length) : FieldedComponentInput R :=
  ⟨fieldedEvenNumberedComponent R input i,fun used =>
    ⟨fieldedEvenNumberedComponent_isPlane R input i used,fieldedEvenNumberedComponent_incident R input i used⟩⟩

def FieldedComponentProgram.rawRecord {R : ResiduePalette P} (input : FieldedComponentInput R) : FieldedComponentRecord :=
  input.val.val.componentNumericRecord

private theorem rawRecord_injective (R : ResiduePalette P) :
    Function.Injective (rawRecord (R := R)) := by
  intro a b same
  apply Subtype.ext
  apply Subtype.ext
  exact FieldedInput.componentNumericRecord_injective same

def FieldedComponentProgram.recordPromise (R : ResiduePalette P) (raw : FieldedComponentRecord) : Prop :=
  ∃ input : FieldedComponentInput R, rawRecord input = raw

def FieldedComponentProgram.rawComponents (R : ResiduePalette P) :=
  (fieldedComponentRecordsProgram P).restrictInput (predicate := FieldedEvenLaw R)

theorem FieldedComponentProgram.rawComponents_correct (R : ResiduePalette P) (input : FieldedEvenInput R) :
    ∀ row ∈ (rawComponents R).run input, recordPromise R row := by
  intro row member
  change row ∈ (fieldedComponentRecordsProgram P).run input.val at member
  rw [fieldedComponentRecordsProgram_exact] at member
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
  exact ⟨fieldedNumberedComponent R input i,rfl⟩

def FieldedComponentProgram.certifiedRawComponents (R : ResiduePalette P) :=
  (proofErasedForallListProgram (recordPromise R) fieldedComponentRecordBits).comp
    ((rawComponents R).certifyOutput (rawComponents_correct R))

private theorem certifiedRawComponents_values (R : ResiduePalette P) (input : FieldedEvenInput R) :
    ((certifiedRawComponents R).run input).map Subtype.val = (rawComponents R).run input :=
  listSubtypeOfForall_map_val _ _ _

def FieldedComponentProgram.parseComponent (R : ResiduePalette P) (row : Subtype (recordPromise R)) :
    FieldedComponentInput R := Classical.choose row.property

@[simp] theorem FieldedComponentProgram.parseComponent_record (R : ResiduePalette P) (row : Subtype (recordPromise R)) :
    rawRecord (parseComponent R row) = row.val := Classical.choose_spec row.property

def FieldedComponentProgram.publicComponent (R : ResiduePalette P) :
    Program (Subtype (recordPromise R)) (FieldedComponentInput R)
      (BitEncoding.restrict fieldedComponentRecordBits (recordPromise R)) (fieldedComponentInputBits R) := by
  let read := fieldedComponentCanonicalProgram P (recordPromise R)
    (fun x => (parseComponent R x).val.val) (parseComponent_record R)
  let writer := (certifiedRecordToFieldedProgram P).comp read
  exact Program.ofPolytime _ _ (parseComponent R) (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (function := parseComponent R)
      (raw := writer.polytime)
    · intro _; rfl
    · intro row
      change (fieldedInputBits P).encode ((parseComponent R row).val.val.certifiedRecord.toFieldedInput) =
        (fieldedInputBits P).encode (parseComponent R row).val.val
      rw [FieldedInput.certifiedRecord_toFieldedInput])

/-- A polynomial-time list of all the marked connected components,
in the actual component machine's order, including isolated sites. -/
def fieldedEvenComponentsProgram (R : ResiduePalette P) :
    Program (FieldedEvenInput R) (List (FieldedComponentInput R))
      (fieldedEvenInputBits R) (listBitEncoding (fieldedComponentInputBits R)) :=
  (mapFramedList (publicComponent R)).comp (certifiedRawComponents R)

/-- The components program lists the numbered components of the input. -/
theorem fieldedEvenComponentsProgram_exact (R : ResiduePalette P) (input : FieldedEvenInput R) :
    (fieldedEvenComponentsProgram R).run input = List.ofFn (fun i => fieldedNumberedComponent R input i) := by
  apply (rawRecord_injective R).list_map
  change (((certifiedRawComponents R).run input).map (parseComponent R)).map rawRecord = _
  rw [List.map_map]
  have read : rawRecord ∘ parseComponent R = Subtype.val :=
    funext (parseComponent_record R)
  rw [read,certifiedRawComponents_values,List.map_ofFn]
  change (fieldedComponentRecordsProgram P).run input.val =
    List.ofFn (fun i => (input.val.numberedComponent i).componentNumericRecord)
  exact fieldedComponentRecordsProgram_exact P input.val

/-- Multiply the exact marked values at the actual emitted component
inputs. All original isolated vertices occur in the same product. -/
theorem fieldedValue_eq_paidComponentsProduct (R : ResiduePalette P) (input : FieldedEvenInput R) :
    fieldedValue P input.val =
      (((fieldedEvenComponentsProgram R).run input).map (fun part => fieldedValue P part.val.val)).prod := by
  rw [fieldedEvenComponentsProgram_exact,List.map_ofFn,List.prod_ofFn]
  exact fieldedValue_eq_numberedComponentsProduct R input

end SymPlGH.Record
