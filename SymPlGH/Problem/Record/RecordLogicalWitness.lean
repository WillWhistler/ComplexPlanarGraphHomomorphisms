module

public import SymPlGH.Problem.Record.RecordLogicalPrefixFrame
public import SymPlGH.Problem.Record.RecordOccurrenceLabels
public import SymPlGH.Problem.Record.RecordSharedLabelFrame
public import SymPlGH.Problem.Record.RecordProductFrame

/-!
# Witnesses on the original logical variables

Identify the physical occurrences using the recorded labels, then
project to the ordered representatives at the front of the word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

variable {d n m : ℕ}

local notation "Frame" => recordFrameCodeBits d
local notation "TieBits" => listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
local notation "ChartBits" => prodBitEncoding natBitEncoding TieBits

/-- The program that restricts a support frame to witnesses on the original logical variables,
    tying the shared labels of the chart. -/
def recordLogicalWitnessProgram (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d) :
    Program (RecordFrameCode d × (ℕ × List (ℕ × ℕ))) (RecordFrameCode d) (prodBitEncoding Frame ChartBits) Frame := by
  let chart := projectSecond Frame ChartBits
  let tied := (recordSharedLabelFrameProgram d fallback op).comp
    ((projectFirst Frame ChartBits).fanout ((projectSecond natBitEncoding TieBits).comp chart))
  exact recordLogicalPrefixFrameProgram.comp (((projectFirst natBitEncoding TieBits).comp chart).fanout tied)

/-- The logical witness is the logical prefix frame of the arity and the shared label frame of the
    frame and ties. -/
@[simp] theorem recordLogicalWitnessProgram_run (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (frame : RecordFrameCode d) (arity : ℕ) (ties : List (ℕ × ℕ)) :
    (recordLogicalWitnessProgram fallback op).run (frame,arity,ties) =
      (recordLogicalPrefixFrameProgram (d := d)).run
        (arity,(recordSharedLabelFrameProgram d fallback op).run (frame,ties)) := by
  simp only [recordLogicalWitnessProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run]

/-- The paid tie and projection operations preserve all support
witnesses of the exact shared entry relation on the logical word. -/
theorem recordLogicalWitnessProgram_for (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (malTsev : IsMalTsev op) {labels : List ℕ} (valid : ValidOccurrenceLabels n m labels)
    (independent : (Fin m → Fin d) → Prop) (logical : (Fin n → Fin d) → Prop)
    (preserved : PreservesRelation op independent) (frame : RecordFrameCode d)
    (frameRead : RecordFrameFor independent frame)
    (sharedRead : ∀ a, independent (a ∘ valid.labelAt) ↔ logical a) :
    RecordFrameFor logical
      ((recordLogicalWitnessProgram fallback op).run (frame,n,labels.mapIdx fun i j => (i,j))) := by
  let ties := labels.mapIdx fun i j => (i,j)
  let tied := (recordSharedLabelFrameProgram d fallback op).run (frame,ties)
  have tiesRead : tied.1 = frame.1 := recordSharedLabelFrameProgram_markers fallback op frame.1 frame.2 ties
  have tiedLength : tied.1.length = m := (congrArg List.length tiesRead).trans frameRead.markers
  have tiedRows : ∀ row ∈ tied.2, row.length = m :=
    recordSharedLabelFrameProgram_rowLength fallback op frame.1 frameRead.markers frame.2 frameRead.rowLength ties
  have full := recordSharedLabelFrameProgram_isFrame fallback op malTsev independent preserved frame.1
    frameRead.markers frame.2 frameRead.rowLength frameRead.frame ties valid.ties_in_range
  have exactFrame := recordLogicalPrefixFrameProgram_isFrame valid.logical_le _ tied.1 tied.2 tiedRows full
  have same : OrderedPrefixRelation valid.logical_le (fun a => independent a ∧ RespectsSharedLabels fallback ties a) =
      logical := by
    funext a
    exact propext ((valid.tiedPrefix_iff fallback independent a).trans (sharedRead a))
  rw [same] at exactFrame
  rw [recordLogicalWitnessProgram_run]
  change RecordFrameFor logical ((recordLogicalPrefixFrameProgram (d := d)).run (n,(tied.1,tied.2)))
  refine ⟨?_,?_,exactFrame⟩
  · rw [recordLogicalPrefixFrameProgram_run,List.length_take,tiedLength,min_eq_left valid.logical_le]
  · intro row member
    rw [recordLogicalPrefixFrameProgram_run,List.mem_map] at member
    obtain ⟨a,ha,rfl⟩ := member
    rw [List.length_take,tiedRows a ha,min_eq_left valid.logical_le]

end SymPlGH.Record
