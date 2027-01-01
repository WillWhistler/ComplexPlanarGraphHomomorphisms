module

public import SymPlGH.Problem.NormOccurrenceChart
public import SymPlGH.Problem.Record.RecordLogicalWitness
public import SymPlGH.Complexity.Structured.MalTsevFullFrameSemantic

/-!
# Support witnesses for a sewn norm record

The independent support frames are joined before the catalogue
ties are imposed. The logical prefix uses the same assignments
as the paired ledger read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured SymPlGH.TwoSorted

variable {d n l r : ℕ}

private abbrev namesBits := listBitEncoding natBitEncoding
abbrev NormWitnessFrame.markersBits := listBitEncoding unitBitEncoding
open NormWitnessFrame
private abbrev framesBits (d : ℕ) := prodBitEncoding (recordFrameCodeBits d) (recordFrameCodeBits d)
private abbrev inputBits (d : ℕ) := prodBitEncoding normWordScopeBits (framesBits d)

/-- The program printing the free record frame. -/
abbrev freeRecordFrameProgram (fallback : Fin d) :
    Program (List Unit) (RecordFrameCode d) markersBits (recordFrameCodeBits d) :=
  (Program.identity markersBits).fanout (malTsevFullFrameProgram d fallback)

/-- The free record frame program on `n` slots gives a record frame for all assignments of `n`
    labels. -/
theorem freeRecordFrameProgram_for (fallback : Fin d) (n : ℕ) :
    RecordFrameFor (fun _ : Fin n → Fin d => True) ((freeRecordFrameProgram fallback).run (List.replicate n ())) := by
  change RecordFrameFor (fun _ : Fin n → Fin d => True)
    (List.replicate n (),(malTsevFullFrameProgram d fallback).run (List.replicate n ()))
  rw [malTsevFullFrameProgram_eq_typed]
  refine ⟨List.length_replicate,?_,?_⟩
  · intro row member
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
    exact List.length_ofFn
  have members : (fun x : Fin n → Fin d => List.ofFn x ∈ (malTsevFullFrameTuples n fallback).map List.ofFn) =
      fun x => x ∈ malTsevFullFrameTuples n fallback := by
    funext x
    apply propext
    simp only [List.mem_map,List.ofFn_injective.eq_iff,exists_eq_right]
  change MalTsevFrame _ (fun x : Fin n → Fin d => List.ofFn x ∈ _)
  rw [members]
  exact malTsevFullFrame_isFrame fallback

end SymPlGH.Record
