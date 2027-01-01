module

public import SymPlGH.Problem.Record.RecordLogicalWitness
public import SymPlGH.Complexity.Structured.MalTsevFrameCoPrefixProgram

/-!
# Joins of frames on the same recorded word

Each child uses the entire logical occurrence word. Join its printed
support to the other child by identifying the two occurrences of every
coordinate, including when the word is empty.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

variable {d n : ℕ}

local notation "Frame" => recordFrameCodeBits d
local notation "Input" => prodBitEncoding Frame Frame
local notation "Markers" => listBitEncoding unitBitEncoding
local notation "Indices" => listBitEncoding natBitEncoding
local notation "Rows" => listBitEncoding (listBitEncoding (finBitEncoding d))

/-- The two product words carry the same ordered coordinate names.
Tie these names and project to the first word. -/
def recordCommonScopeJoinFrameProgram (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d) :
    Program (RecordFrameCode d × RecordFrameCode d) (RecordFrameCode d) Input Frame := by
  let markers := (projectFirst Markers Rows).comp (projectFirst Frame Frame)
  let indices := malTsevFrameCoordinateIndicesProgram.comp markers
  let labels := (appendFramedList natBitEncoding).comp (indices.fanout indices)
  let ties := (enumerateFramedList natBitEncoding).comp labels
  let arity := (lengthFramedList unitBitEncoding).comp markers
  exact (recordLogicalWitnessProgram fallback op).comp
    ((appendRecordFrameProgram d).fanout (arity.fanout ties))

private theorem valid_double_range (n : ℕ) : ValidOccurrenceLabels n (n+n) (List.range n ++ List.range n) := by
  refine ⟨by simp,?_,?_⟩
  · intro i mem
    simpa only [List.mem_append,List.mem_range,or_self] using mem
  · simp only [List.take_append_of_le_length (by simp : n ≤ (List.range n).length)]
    simp

private theorem doubleRange_left (i : Fin n) : (valid_double_range n).labelAt (Fin.castAdd n i) = i := by
  apply Fin.ext
  change (List.range n ++ List.range n)[i.val] = i.val
  rw [List.getElem_append_left (by simpa only [List.length_range] using i.isLt),List.getElem_range]

private theorem doubleRange_right (i : Fin n) : (valid_double_range n).labelAt (Fin.natAdd n i) = i := by
  apply Fin.ext
  change (List.range n ++ List.range n)[n+i.val] = i.val
  rw [List.getElem_append_right (by simp),List.getElem_range]
  simp

/-- A paid join uses frames of the two exact relations over the
same logical scope. Cartesian products are of witness rows. -/
theorem recordCommonScopeJoinFrameProgram_for (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev op) (left right : (Fin n → Fin d) → Prop)
    (leftClosed : PreservesRelation op left) (rightClosed : PreservesRelation op right)
    (first second : RecordFrameCode d) (firstGood : RecordFrameFor left first) (secondGood : RecordFrameFor right second) :
    RecordFrameFor (fun pins => left pins ∧ right pins) ((recordCommonScopeJoinFrameProgram fallback op).run (first,second)) := by
  let valid := valid_double_range n
  have shared (pins : Fin n → Fin d) : AppendRecordRelation left right (pins ∘ valid.labelAt) ↔ left pins ∧ right pins := by
    have l : (pins ∘ valid.labelAt) ∘ Fin.castAdd n = pins := funext fun i => congrArg pins (doubleRange_left i)
    have r : (pins ∘ valid.labelAt) ∘ Fin.natAdd n = pins := funext fun i => congrArg pins (doubleRange_right i)
    rw [AppendRecordRelation,l,r]
  simp only [recordCommonScopeJoinFrameProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    lengthFramedList_run,malTsevFrameCoordinateIndicesProgram_run,appendFramedList_run,enumerateFramedList_run,
    firstGood.markers]
  exact recordLogicalWitnessProgram_for fallback op malTsev valid _ _
    (appendRecordRelation_preserves leftClosed rightClosed) _ (appendRecordFrameProgram_for firstGood secondGood) shared

end SymPlGH.Record
