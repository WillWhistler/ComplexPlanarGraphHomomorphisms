module

public import SymPlGH.Problem.Fielded.FieldedComponentInput
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedPublicWriter

/-!
# All fielded component records from one original public word

The original graph supplies the paid partition. Its edge and mark
tables stay available while each numbered component is printed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

variable {l r : ℕ} {P : Presentation l r}

abbrev N_fieldedComponentWriter := natBitEncoding
abbrev U_fieldedComponentWriter := unaryNatBitEncoding
abbrev E_fieldedComponentWriter := prodBitEncoding N_fieldedComponentWriter N_fieldedComponentWriter
abbrev FieldedComponentWriter.Graph := prodBitEncoding U_fieldedComponentWriter (prodBitEncoding U_fieldedComponentWriter (listBitEncoding E_fieldedComponentWriter))
open FieldedComponentWriter
abbrev Rows_fieldedComponentWriter := listBitEncoding (listBitEncoding N_fieldedComponentWriter)
abbrev FieldedComponentWriter.Marks := prodBitEncoding Rows_fieldedComponentWriter Rows_fieldedComponentWriter

def graphTuple (g : GraphCode) : FieldedComponentGraph :=
  (g.leftVertices,g.rightVertices,g.edges)

def graphOfTuple (g : FieldedComponentGraph) : GraphCode :=
  ⟨g.1,g.2.1,g.2.2⟩

def graphTupleProgram : Program GraphCode FieldedComponentGraph graphNumericEncoding Graph :=
  Program.ofPolytime _ _ graphTuple (by
    exact Complexity.PolytimeComputable.transport_encoding
      (inputMap := graphTuple) (function := graphTuple)
      (raw := (Program.identity Graph).polytime) (fun _ => rfl) (fun _ => rfl))

def graphOfTupleProgram : Program FieldedComponentGraph GraphCode Graph graphNumericEncoding :=
  Program.ofPolytime _ _ graphOfTuple (by
    apply Complexity.PolytimeComputable.transport_encoding
      (inputMap := (id : FieldedComponentGraph → FieldedComponentGraph))
      (function := graphOfTuple) (raw := (Program.identity Graph).polytime)
    · intro _; rfl
    · intro _; rfl)

/-- The numeric fielded word, with exactly the original mark rows. -/
def FieldedInput.componentNumericRecord (input : FieldedInput P) : FieldedComponentRecord :=
  (graphTuple input.graph.val,input.publicRecord.2)

/-- The component numeric record of fielded input is injective. -/
theorem FieldedInput.componentNumericRecord_injective :
    Function.Injective (FieldedInput.componentNumericRecord : FieldedInput P → FieldedComponentRecord) := by
  intro a b eq
  apply FieldedInput.publicRecord_injective P
  apply Prod.ext
  · apply Subtype.ext
    exact congrArg (graphOfTuple ∘ Prod.fst) eq
  · exact congrArg (fun rec : FieldedComponentRecord => rec.2) eq

private theorem read_component_rows {n : ℕ} {A : Type} (row : Fin n → A)
    (selected : List ℕ) (address : Fin selected.length → Fin n)
    (read : ∀ i, (address i).val = selected.get i) (fallback : A) :
    List.ofFn (fun i => row (address i)) =
      selected.map (fun i => (List.ofFn row)[i]?.getD fallback) := by
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  change row (address i) = (List.ofFn row)[selected.get i]?.getD fallback
  rw [← read i]
  simp only [List.getElem?_ofFn,(address i).isLt,↓reduceDIte,Option.getD_some]

/-- Rereading the printed component returns exactly its typed source
graph and original mark words. -/
theorem FieldedInput.numberedComponent_numericRecord (input : FieldedInput P)
    (i : Fin input.graph.completionComponentParts.length) :
    (input.numberedComponent i).componentNumericRecord =
      fieldedComponentRecord input.componentNumericRecord (input.graph.completionComponentParts.get i) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · exact read_component_rows (fun v => (input.leftMarks v).map Fin.val)
      (input.graph.componentLeftAddresses i) (fun v => (input.graph.componentLeftNumbering i v).val)
      (input.graph.componentLeftNumbering_read i) []
  · exact read_component_rows (fun v => (input.rightMarks v).map Fin.val)
      (input.graph.componentRightAddresses i) (fun v => (input.graph.componentRightNumbering i v).val)
      (input.graph.componentRightNumbering_read i) []

/-- The public graph parser and the paid component
partition consume the same original graph word. -/
def fieldedComponentRecordsProgram (P : Presentation l r) :
    Program (FieldedInput P) (List FieldedComponentRecord)
      (fieldedInputBits P) (listBitEncoding fieldedComponentRecordBits) := by
  let source := fieldedCanonicalRecordProgram P
  let graph := (projectFirst publicInputBits Marks).comp source
  let marks := (projectSecond publicInputBits Marks).comp source
  let code := graphTupleProgram.comp (PlaneInput.publicToNumericProgram.comp graph)
  let parts := PlaneInput.completionComponentPartsProgram.comp graph
  exact (retainedWordRow fieldedComponentRecordProgram).comp ((code.fanout marks).fanout parts)

/-- The component records of a fielded input list the numeric record of each numbered component in
    order. -/
theorem fieldedComponentRecordsProgram_exact (P : Presentation l r) (input : FieldedInput P) :
    (fieldedComponentRecordsProgram P).run input =
      List.ofFn (fun i => (input.numberedComponent i).componentNumericRecord) := by
  simp only [fieldedComponentRecordsProgram,Program.comp_run,Program.fanout_run,retainedWordRow_run,
    PlaneInput.completionComponentPartsProgram_run,fieldedComponentRecordProgram_run]
  change input.graph.completionComponentParts.map (fieldedComponentRecord input.componentNumericRecord) = _
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  exact (input.numberedComponent_numericRecord i).symm

/-- Serialize the fielded public record carried by a typed copy of
the same raw component packet. -/
def fieldedComponentCanonicalProgram (P : Presentation l r)
    (valid : FieldedComponentRecord → Prop) (decode : Subtype valid → FieldedInput P)
    (reads : ∀ r, (decode r).componentNumericRecord = r.val) :
    Program (Subtype valid) (CertifiedFieldedRecord P)
      (BitEncoding.restrict fieldedComponentRecordBits valid)
      (BitEncoding.restrict canonicalRecordBits (FieldedRecordValid P)) := by
  let graph := GraphCode.numericToPublicProgram.comp (graphOfTupleProgram.comp (projectFirst Graph Marks))
  let word := graph.fanout (projectSecond Graph Marks)
  exact Program.ofPolytime _ _ (fun r => (decode r).certifiedRecord) (by
    apply Complexity.PolytimeComputable.transport_encoding
      (inputMap := Subtype.val) (function := fun r => (decode r).certifiedRecord)
      (raw := word.polytime)
    · intro r; rfl
    · intro r
      have exactRecord := reads r
      change (prodBitEncoding _ Marks).encode (word.run r.val) =
        canonicalRecordBits.encode (decode r).publicRecord
      rw [← exactRecord]
      rfl)

end SymPlGH.TwoSorted
