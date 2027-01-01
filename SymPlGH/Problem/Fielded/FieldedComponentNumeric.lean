module

public import SymPlGH.Problem.Fielded.FieldedComponentParts
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedTypedRecord
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Print numbered fielded component records

Each part is split into the two original shores. Retain all its
edge occurrences in source order and look up both endpoints in
those shore lists. The mark rows are copied at the same addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured

/-- A component graph: shore counts and edges. -/
abbrev FieldedComponentGraph := ℕ × (ℕ × List (ℕ × ℕ))
/-- A component record: a graph and its mark rows. -/
abbrev FieldedComponentRecord := FieldedComponentGraph × (MarkRows × MarkRows)

abbrev N_fieldedComponentNumeric := natBitEncoding
abbrev U_fieldedComponentNumeric := unaryNatBitEncoding
private abbrev B := boolBitEncoding
abbrev E_fieldedComponentNumeric := prodBitEncoding N_fieldedComponentNumeric N_fieldedComponentNumeric
abbrev FieldedComponentNumeric.Edges := listBitEncoding E_fieldedComponentNumeric
open FieldedComponentNumeric
abbrev L_fieldedComponentNumeric := listBitEncoding N_fieldedComponentNumeric
abbrev FieldedComponentNumeric.Sides := prodBitEncoding L_fieldedComponentNumeric L_fieldedComponentNumeric
abbrev FieldedComponentNumeric.Marks := listBitEncoding L_fieldedComponentNumeric
abbrev FieldedComponentNumeric.MarkPair := prodBitEncoding Marks Marks
abbrev FieldedComponentNumeric.Graph := prodBitEncoding U_fieldedComponentNumeric (prodBitEncoding U_fieldedComponentNumeric Edges)

/-- The bit encoding of `FieldedComponentRecord`, as pairs of `Graph` and `MarkPair`. -/
abbrev fieldedComponentRecordBits : BitEncoding FieldedComponentRecord :=
  prodBitEncoding Graph MarkPair

/-- The original addresses on the left shore of a printed part. -/
def fieldedComponentLeft (left : ℕ) (part : List ℕ) : List ℕ :=
  part.filter (fun address => decide (address < left))

/-- The original right addresses without the left shore offset. -/
def fieldedComponentRight (left : ℕ) (part : List ℕ) : List ℕ :=
  (part.filter (fun address => decide (left ≤ address))).map (fun address => address-left)

def fieldedComponentSidesProgram :
    Program (ℕ × List ℕ) (List ℕ × List ℕ) (prodBitEncoding N_fieldedComponentNumeric L_fieldedComponentNumeric) Sides := by
  let Input := prodBitEncoding N_fieldedComponentNumeric L_fieldedComponentNumeric
  let copy := Program.identity Input
  let row := projectSecond N_fieldedComponentNumeric L_fieldedComponentNumeric
  let bounds := projectFirst Input N_fieldedComponentNumeric
  let address := projectSecond Input N_fieldedComponentNumeric
  let leftCount := (projectFirst N_fieldedComponentNumeric L_fieldedComponentNumeric).comp bounds
  let left := lessThan.comp (address.fanout leftCount)
  let right := lessThan.comp (leftCount.fanout (successor.comp address))
  let shift := subtract.comp (address.fanout leftCount)
  let leftSites := retainedFramedFilter Input N_fieldedComponentNumeric row left
  let rightSites := retainedFramedFilter Input N_fieldedComponentNumeric row right
  exact leftSites.fanout ((retainedWordRow shift).comp (copy.fanout rightSites))

@[simp] theorem fieldedComponentSidesProgram_run (left : ℕ) (part : List ℕ) :
    fieldedComponentSidesProgram.run (left,part) = (fieldedComponentLeft left part,fieldedComponentRight left part) := by
  simp only [fieldedComponentSidesProgram,Program.fanout_run,Program.comp_run,Program.identity_run,
    retainedFramedFilter_run,retainedWordRow_run,projectFirst_run,projectSecond_run,lessThan_run,
    successor_run,subtract_run,fieldedComponentLeft,fieldedComponentRight,Nat.lt_succ_iff]

/-- Keep each original occurrence whose left endpoint belongs to this
part. Its two local addresses come from the same shore lists. -/
def fieldedComponentEdgeRows (left right : List ℕ) (edges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (edges.filter (fun e => decide (e.1 ∈ left))).map (fun e => (left.idxOf e.1,right.idxOf e.2))

def fieldedComponentEdgesProgram :
    Program ((List ℕ × List ℕ) × List (ℕ × ℕ)) (List (ℕ × ℕ))
      (prodBitEncoding Sides Edges) Edges := by
  let Input := prodBitEncoding Sides Edges
  let context := projectFirst Input E_fieldedComponentNumeric
  let row := projectSecond Input E_fieldedComponentNumeric
  let left := (projectFirst L_fieldedComponentNumeric L_fieldedComponentNumeric).comp ((projectFirst Sides Edges).comp context)
  let vertex := (projectFirst N_fieldedComponentNumeric N_fieldedComponentNumeric).comp row
  let ix := (firstIndexFramedList N_fieldedComponentNumeric).comp (vertex.fanout left)
  let present := lessThan.comp (ix.fanout ((lengthFramedList N_fieldedComponentNumeric).comp left))
  let kept := retainedFramedFilter Input E_fieldedComponentNumeric (projectSecond Sides Edges) present
  let frame := projectFirst Sides E_fieldedComponentNumeric
  let edge := projectSecond Sides E_fieldedComponentNumeric
  let first := (firstIndexFramedList N_fieldedComponentNumeric).comp
    (((projectFirst N_fieldedComponentNumeric N_fieldedComponentNumeric).comp edge).fanout ((projectFirst L_fieldedComponentNumeric L_fieldedComponentNumeric).comp frame))
  let second := (firstIndexFramedList N_fieldedComponentNumeric).comp
    (((projectSecond N_fieldedComponentNumeric N_fieldedComponentNumeric).comp edge).fanout ((projectSecond L_fieldedComponentNumeric L_fieldedComponentNumeric).comp frame))
  exact (retainedWordRow (first.fanout second)).comp ((projectFirst Sides Edges).fanout kept)

@[simp] theorem fieldedComponentEdgesProgram_run (left right : List ℕ) (edges : List (ℕ × ℕ)) :
    fieldedComponentEdgesProgram.run ((left,right),edges) = fieldedComponentEdgeRows left right edges := by
  simp only [fieldedComponentEdgesProgram,Program.comp_run,Program.fanout_run,retainedWordRow_run,
    retainedFramedFilter_run,projectFirst_run,projectSecond_run,firstIndexFramedList_run,
    lessThan_run,lengthFramedList_run,fieldedComponentEdgeRows,List.idxOf_lt_length_iff]

def gatherMarks : Program (MarkRows × List ℕ) MarkRows (prodBitEncoding Marks L_fieldedComponentNumeric) Marks :=
  retainedWordRow ((selectFramedListGetD L_fieldedComponentNumeric []).comp
    ((projectSecond Marks N_fieldedComponentNumeric).fanout (projectFirst Marks N_fieldedComponentNumeric)))

/-- The numeric component packet in the original paid layout,
including every repeated mark in its stored order. -/
def fieldedComponentRecord (source : FieldedComponentRecord) (part : List ℕ) : FieldedComponentRecord :=
  let left := fieldedComponentLeft source.1.1 part
  let right := fieldedComponentRight source.1.1 part
  ((left.length,right.length,fieldedComponentEdgeRows left right source.1.2.2),
    (left.map (fun v => source.2.1[v]?.getD []),right.map (fun v => source.2.2[v]?.getD [])))

/-- Print a component using only the supplied genuine numbered part
and the original public numeric record. All counts are framed. -/
def fieldedComponentRecordProgram :
    Program (FieldedComponentRecord × List ℕ) FieldedComponentRecord
      (prodBitEncoding fieldedComponentRecordBits L_fieldedComponentNumeric) fieldedComponentRecordBits := by
  let record := projectFirst fieldedComponentRecordBits L_fieldedComponentNumeric
  let part := projectSecond fieldedComponentRecordBits L_fieldedComponentNumeric
  let graph := (projectFirst Graph MarkPair).comp record
  let leftCount := unaryToBinary.comp ((projectFirst U_fieldedComponentNumeric (prodBitEncoding U_fieldedComponentNumeric Edges)).comp graph)
  let sides := fieldedComponentSidesProgram.comp (leftCount.fanout part)
  let left := (projectFirst L_fieldedComponentNumeric L_fieldedComponentNumeric).comp sides
  let right := (projectSecond L_fieldedComponentNumeric L_fieldedComponentNumeric).comp sides
  let edges := (projectSecond U_fieldedComponentNumeric Edges).comp ((projectSecond U_fieldedComponentNumeric (prodBitEncoding U_fieldedComponentNumeric Edges)).comp graph)
  let retained := fieldedComponentEdgesProgram.comp (sides.fanout edges)
  let count := framedListLengthUnary N_fieldedComponentNumeric
  let code := (count.comp left).fanout ((count.comp right).fanout retained)
  let marks := (projectSecond Graph MarkPair).comp record
  let leftMarks := gatherMarks.comp (((projectFirst Marks Marks).comp marks).fanout left)
  let rightMarks := gatherMarks.comp (((projectSecond Marks Marks).comp marks).fanout right)
  exact code.fanout (leftMarks.fanout rightMarks)

/-- The program computes `fieldedComponentRecord source part`. -/
@[simp] theorem fieldedComponentRecordProgram_run (source : FieldedComponentRecord) (part : List ℕ) :
    fieldedComponentRecordProgram.run (source,part) = fieldedComponentRecord source part := by
  rcases source with ⟨⟨left,right,edges⟩,lm,rm⟩
  simp only [fieldedComponentRecordProgram,Program.fanout_run,Program.comp_run,projectFirst_run,
    projectSecond_run,unaryToBinary_run,fieldedComponentSidesProgram_run,framedListLengthUnary_run,
    fieldedComponentEdgesProgram_run,gatherMarks,retainedWordRow_run,selectFramedListGetD_run,
    fieldedComponentRecord]

end SymPlGH.TwoSorted
