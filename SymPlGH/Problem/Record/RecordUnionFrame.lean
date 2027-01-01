module

public import SymPlGH.Problem.Record.RecordProductFrame
public import SymPlGH.Problem.CaiChen.CaiChenUnionExpandedFrameSemantic
public import SymPlGH.Complexity.Structured.MalTsevFrameCompressionTotal
public import SymPlGH.Complexity.Structured.MalTsevFrameRowsBridge

/-!
# A small frame for the union of state pieces

The constituent frames share one physical occurrence word.
The Cai–Chen union program retains all co-prefix pairs, then
the frame compressor bounds the output independently of the
number of child witnesses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen

variable {d n : ℕ}

abbrev RecordUnionFrame.markersBits := listBitEncoding unitBitEncoding
open RecordUnionFrame

/-- The markers are kept while the expanded union frame is
compressed, including at arity zero. -/
def recordUnionFrameProgram (d : ℕ) (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d) :
    Program (List Unit × List (RecordFrameCode d)) (RecordFrameCode d)
      (prodBitEncoding markersBits (listBitEncoding (recordFrameCodeBits d))) (recordFrameCodeBits d) := by
  let markers := projectFirst markersBits (listBitEncoding (recordFrameCodeBits d))
  let candidates := unionExpandedFrameProgram d fallback op
  let rows := (malTsevTotalCompressedFrameProgram d op).comp (markers.fanout candidates)
  exact markers.fanout rows

/-- The union frame program returns the markers with the compressed frame rows of the expanded
    union of the parts. -/
@[simp] theorem recordUnionFrameProgram_run
    (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (parts : List (RecordFrameCode d)) :
    (recordUnionFrameProgram d fallback op).run (markers,parts) =
      (markers,malTsevTotalCompressedFrameRows d op markers
        (unionExpandedFrameRows d fallback op markers parts)) := by
  simp [recordUnionFrameProgram]

/-- The union frame has at most `1 + n d` rows, where `n` is the number of markers. -/
theorem recordUnionFrameProgram_rowCount_le
    (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit) (parts : List (RecordFrameCode d)) :
    ((recordUnionFrameProgram d fallback op).run (markers,parts)).2.length ≤ 1 + markers.length*d := by
  rw [recordUnionFrameProgram_run]
  exact malTsevTotalCompressedFrameRows_card_le d op _ _

/-- A piece may be indexed by its routed state tuple. If two
such tuples print the same frame, the represented relations
are equal by Mal'tsev generation. -/
theorem recordUnionFrameProgram_for {Key : Type*}
    (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d) (malTsev : IsMalTsev op)
    (relation : Key → (Fin n → Fin d) → Prop) (code : Key → RecordFrameCode d) (keys : List Key)
    (forPiece : ∀ key ∈ keys, RecordFrameFor (relation key) (code key))
    (closed : ∀ key ∈ keys, PreservesRelation op (relation key))
    (unionClosed : PreservesRelation op (fun a => ∃ key ∈ keys, relation key a))
    (markers : List Unit) (size : markers.length = n) :
    RecordFrameFor (fun a => ∃ key ∈ keys, relation key a)
      ((recordUnionFrameProgram d fallback op).run (markers,keys.map code)) := by
  let parts := keys.map code
  let reads (part : RecordFrameCode d) := fun a : Fin n → Fin d =>
    TernaryClosure (tupleTernaryOperation op) (fun t => List.ofFn t ∈ part.2) a
  have exactRead (key : Key) (mem : key ∈ keys) : reads (code key) = relation key := by
    funext a
    apply propext
    exact malTsevFrame_closure_iff op malTsev (relation key) _ (closed key mem) (forPiece key mem).frame a
  have good : ∀ part ∈ parts, part.1.length = n ∧
      (∀ row ∈ part.2, row.length = n) ∧ PreservesRelation op (reads part) ∧
      MalTsevFrame (reads part) (fun a => List.ofFn a ∈ part.2) := by
    intro part member
    obtain ⟨key,mem,rfl⟩ := List.mem_map.mp member
    rw [exactRead key mem]
    exact ⟨(forPiece key mem).markers,(forPiece key mem).rowLength,closed key mem,(forPiece key mem).frame⟩
  have same : (fun a => ∃ part ∈ parts, reads part a) = (fun a => ∃ key ∈ keys, relation key a) := by
    funext a
    apply propext
    constructor
    · rintro ⟨part,mem,holds⟩
      obtain ⟨key,found,rfl⟩ := List.mem_map.mp mem
      exact ⟨key,found,exactRead key found ▸ holds⟩
    · rintro ⟨key,mem,holds⟩
      exact ⟨code key,List.mem_map.mpr ⟨key,mem,rfl⟩,(exactRead key mem).symm ▸ holds⟩
  let rows := unionExpandedFrameRows d fallback op markers parts
  have lengths : ∀ row ∈ rows, row.length = n :=
    unionExpandedFrameRows_length fallback op malTsev reads parts good markers size
  have expanded := unionExpandedFrameRows_isFrame fallback op malTsev reads parts good
    (same.symm ▸ unionClosed) markers size
  rw [same] at expanded
  let typed := malTsevTypedRows fallback n rows
  have frame := malTsevFrame_typedRows fallback (fun a => ∃ key ∈ keys, relation key a)
    rows lengths expanded
  have small := malTsevTotalCompressedFrameProgram_isFrame op malTsev _ unionClosed typed frame markers size
  dsimp only [typed] at small
  rw [malTsevTypedRows_map_ofFn fallback rows lengths,malTsevTotalCompressedFrameProgram_run] at small
  rw [recordUnionFrameProgram_run]
  refine ⟨size,?_,small⟩
  intro row member
  exact (malTsevTotalCompressedFrameRows_row_length d op markers rows
    (fun a ha => (lengths a ha).trans size.symm) row member).trans size

end SymPlGH.Record
