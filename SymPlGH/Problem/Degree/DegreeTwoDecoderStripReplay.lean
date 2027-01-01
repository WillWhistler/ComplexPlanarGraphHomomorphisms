module

public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootFan
public import SymPlGH.Problem.PhysicalCopiedRootLayout
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Append the ordered strip rows of the true COPY visits

The actual decorated contour selects the decoder occurrences. Each
of these legs gains one strip at the root end. Its row refers to the
same old middle word, while its own address names that one occurrence
of the crossing. Physical corner addresses have a separate directory.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Source SymPlGH.Source.MapCode

/-- Decoder strip paths: a list of numbers and the strip rows. -/
abbrev DecoderStripPaths := List ℕ × List (List ℕ)

/-- A path is stored from its decoder toward its COPY root. -/
def DecoderStripPaths.read (paths : DecoderStripPaths) (id : ℕ) : List ℕ :=
  paths.2[paths.1.idxOf id]?.getD []

abbrev N_degreeTwoDecoderStripReplay := natBitEncoding
abbrev B_degreeTwoDecoderStripReplay := boolBitEncoding
abbrev DegreeTwoDecoderStripReplay.Names := listBitEncoding N_degreeTwoDecoderStripReplay
open DegreeTwoDecoderStripReplay
abbrev Rows_degreeTwoDecoderStripReplay := listBitEncoding Names
/-- The bit encoding of `DecoderStripPaths`, as pairs of `Names` and `Rows`. -/
abbrev decoderStripPathsBits : BitEncoding DecoderStripPaths := prodBitEncoding Names Rows_degreeTwoDecoderStripReplay
abbrev DegreeTwoDecoderStripReplay.Port := physicalRootPortBits
abbrev DegreeTwoDecoderStripReplay.Ports := listBitEncoding Port
abbrev Roots_degreeTwoDecoderStripReplay := listBitEncoding Ports
abbrev DegreeTwoDecoderStripReplay.Step := fieldedCheckerboardStepBits
abbrev DegreeTwoDecoderStripReplay.Fan := prodBitEncoding Step Roots_degreeTwoDecoderStripReplay
abbrev Pair_degreeTwoDecoderStripReplay := prodBitEncoding N_degreeTwoDecoderStripReplay N_degreeTwoDecoderStripReplay
abbrev Field_degreeTwoDecoderStripReplay := prodBitEncoding Names N_degreeTwoDecoderStripReplay

/-- Turn at the original connector in its own decorated COPY row,
keeping precisely the physical ports in traversal order. -/
def degreeTwoDecoratedVisitsProgram : Program (FieldedCheckerboardStep × RootRoster)
    (List DecoratedRootSlot) Fan Ports := by
  let step := projectFirst Step Roots_degreeTwoDecoderStripReplay
  let words := projectSecond Step Roots_degreeTwoDecoderStripReplay
  let mark := ((constant Step B_degreeTwoDecoderStripReplay false).fanout degreeTwoStepAnchorProgram).comp step
  let row := (rootWordContainingPortProgram Port).comp (mark.fanout words)
  let opened := (degreeTwoPhysicalVisitsProgram Port).comp (row.fanout mark)
  let cornerRows := listBitEncoding physicalCornerTurnRowBits
  let state := prodBitEncoding numericCheckerboardScheduleStateBits cornerRows
  let move := prodBitEncoding (optionBitEncoding numericCheckerboardPhysicalMoveBits)
    numericCheckerboardScheduleStateBits
  let black := (mapFramedList (projectFirst N_degreeTwoDecoderStripReplay Pair_degreeTwoDecoderStripReplay)).comp
    ((projectSecond numericCheckerboardScheduleStateBits cornerRows).comp ((projectFirst state move).comp step))
  exact physicalVisitsOfRootContourProgram.comp (black.fanout opened)

/-- The decoder row forgets geometric flags only after taking the
actual based turn in the selected decorated contour. -/
def degreeTwoDecoderFanProgram : Program (FieldedCheckerboardStep × RootRoster) (List ℕ) Fan Names :=
  (mapFramedList (projectSecond B_degreeTwoDecoderStripReplay N_degreeTwoDecoderStripReplay)).comp
    ((filterFramedList (projectFirst B_degreeTwoDecoderStripReplay N_degreeTwoDecoderStripReplay)).comp degreeTwoDecoratedVisitsProgram)

abbrev PathControl := prodBitEncoding N_degreeTwoDecoderStripReplay decoderStripPathsBits
abbrev PathInput := prodBitEncoding PathControl Pair_degreeTwoDecoderStripReplay

def extendedDecoderPathProgram : Program ((ℕ × DecoderStripPaths) × (ℕ × ℕ))
    (List ℕ) PathInput Names := by
  let control := projectFirst PathControl Pair_degreeTwoDecoderStripReplay
  let visit := projectSecond PathControl Pair_degreeTwoDecoderStripReplay
  let base := (projectFirst N_degreeTwoDecoderStripReplay decoderStripPathsBits).comp control
  let paths := (projectSecond N_degreeTwoDecoderStripReplay decoderStripPathsBits).comp control
  let index := (projectFirst N_degreeTwoDecoderStripReplay N_degreeTwoDecoderStripReplay).comp visit
  let decoder := (projectSecond N_degreeTwoDecoderStripReplay N_degreeTwoDecoderStripReplay).comp visit
  let path := (firstValueForKey N_degreeTwoDecoderStripReplay Names []).comp (decoder.fanout paths)
  let next := add.comp (base.fanout index)
  exact (appendFramedList N_degreeTwoDecoderStripReplay).comp (path.fanout ((singletonFramedList N_degreeTwoDecoderStripReplay).comp next))

private theorem extendedDecoderPathProgram_run (base : ℕ) (paths : DecoderStripPaths) (index id : ℕ) :
    extendedDecoderPathProgram.run ((base,paths),index,id) = paths.read id ++ [base+index] := rfl

abbrev StripInput := prodBitEncoding decoderStripPathsBits Field_degreeTwoDecoderStripReplay
abbrev DegreeTwoDecoderStripReplay.Write := prodBitEncoding decoderStripPathsBits Names

/-- Allocate the new strip addresses consecutively. A selected
path extends by its fresh address; the previous path rows remain
available below the new keys. -/
def decoderFanStripReplayProgram : Program (List ℕ × (DecoderStripPaths × (List ℕ × ℕ)))
    (DecoderStripPaths × List ℕ) (prodBitEncoding Names StripInput) Write := by
  let visits := projectFirst Names StripInput
  let prior := projectSecond Names StripInput
  let paths := (projectFirst decoderStripPathsBits Field_degreeTwoDecoderStripReplay).comp prior
  let strips := (projectSecond decoderStripPathsBits Field_degreeTwoDecoderStripReplay).comp prior
  let words := (projectFirst Names N_degreeTwoDecoderStripReplay).comp strips
  let middle := (projectSecond Names N_degreeTwoDecoderStripReplay).comp strips
  let base := (lengthFramedList N_degreeTwoDecoderStripReplay).comp words
  let newPaths := (retainedWordRow extendedDecoderPathProgram).comp
    ((base.fanout paths).fanout ((enumerateFramedList N_degreeTwoDecoderStripReplay).comp visits))
  let keys := (appendFramedList N_degreeTwoDecoderStripReplay).comp (visits.fanout ((projectFirst Names Rows_degreeTwoDecoderStripReplay).comp paths))
  let values := (appendFramedList Names).comp (newPaths.fanout ((projectSecond Names Rows_degreeTwoDecoderStripReplay).comp paths))
  let refs := (retainedWordRow (projectFirst N_degreeTwoDecoderStripReplay N_degreeTwoDecoderStripReplay)).comp (middle.fanout visits)
  exact (keys.fanout values).fanout ((appendFramedList N_degreeTwoDecoderStripReplay).comp (words.fanout refs))

/-- Replaying a decoder fan strip puts the fan in front of the path identifiers, gives each fan
    identifier its read path extended by its new word index, and appends one `middle` word per fan
    entry. -/
theorem decoderFanStripReplayProgram_run (fan : List ℕ)
    (paths : DecoderStripPaths) (words : List ℕ) (middle : ℕ) :
    decoderFanStripReplayProgram.run (fan,paths,words,middle) =
      ((fan ++ paths.1, (fan.mapIdx fun j id => paths.read id ++ [words.length+j]) ++ paths.2),
        words ++ List.replicate fan.length middle) := by
  simp only [decoderFanStripReplayProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    appendFramedList_run,retainedWordRow_run,lengthFramedList_run,enumerateFramedList_run]
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply congrArg (· ++ paths.2)
      apply List.ext_getElem
      · simp only [List.length_map,List.length_mapIdx]
      · intro i _ _
        simp only [List.getElem_map,List.getElem_mapIdx]
        exact extendedDecoderPathProgram_run words.length paths i _
  · rw [List.map_const']

/-- Each decoder gains the next visit of the same paid word.
Earlier paths and strip handles retain their original reads. -/
theorem decoderFanStripReplayProgram_addresses (fan : List ℕ)
    (paths : DecoderStripPaths) (words : List ℕ) (middle : ℕ)
    (aligned : paths.1.length = paths.2.length)
    (distinct : fan.Nodup) :
    let out := decoderFanStripReplayProgram.run (fan,paths,words,middle)
    out.1.1.length = paths.1.length+fan.length ∧ out.1.1.length = out.1.2.length ∧
      out.2.length = words.length+fan.length ∧
      (∀ i < words.length, out.2[i]? = words[i]?) ∧
      (∀ name, name ∉ fan → out.1.read name = paths.read name) ∧
      ∀ j : Fin fan.length, let name := fan.get j
        out.1.read name = paths.read name ++ [words.length+j.val] ∧
        out.2[words.length+j.val]? = some middle := by
  intro out
  have compiled : out = ((fan ++ paths.1,(fan.mapIdx fun j id => paths.read id ++ [words.length+j]) ++ paths.2),
      words ++ List.replicate fan.length middle) := decoderFanStripReplayProgram_run fan paths words middle
  rw [compiled]
  refine ⟨by simp only [List.length_append,Nat.add_comm],?_,?_,?_,?_,?_⟩
  · simp only [List.length_append,List.length_mapIdx,aligned]
  · simp only [List.length_append,List.length_replicate]
  · intro i inOld
    exact List.getElem?_append_left inOld
  · intro id outside
    unfold DecoderStripPaths.read
    simp only [List.idxOf_append_of_notMem outside]
    rw [List.getElem?_append_right (by simp only [List.length_mapIdx]; omega), List.length_mapIdx,
        Nat.add_sub_cancel_left]
  · intro j name
    let named := List.get_mem fan j
    change DecoderStripPaths.read (fan ++ paths.1, (fan.mapIdx fun j id => paths.read id ++ [words.length+j]) ++
        paths.2) name =
      paths.read name ++ [words.length+j.val] ∧ _
    have at_name : fan.idxOf name = j.val := distinct.idxOf_getElem _ _
    have inRows : j.val < (fan.mapIdx fun j id => paths.read id ++ [words.length+j]).length := by
      simpa only [List.length_mapIdx] using j.isLt
    constructor
    · change (((fan.mapIdx fun j id => paths.read id ++ [words.length+j]) ++
        paths.2)[(fan ++ paths.1).idxOf name]?).getD [] = _
      rw [List.idxOf_append_of_mem named,at_name,List.getElem?_append_left inRows,List.getElem?_eq_getElem inRows,
        List.getElem_mapIdx,Option.getD_some]
      rfl
    · change (words ++ List.replicate fan.length middle)[words.length+j.val]? = _
      rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      simp only [List.getElem?_replicate,j.isLt,ite_true]

/-- Read the original degree-two fan and replay that word on
the decoder visits in its physical contour order. -/
def degreeTwoDecoderStripReplayProgram : Program
    ((FieldedCheckerboardStep × RootRoster) × (DecoderStripPaths × (List ℕ × ℕ)))
    (DecoderStripPaths × List ℕ) (prodBitEncoding Fan StripInput) Write :=
  decoderFanStripReplayProgram.comp (degreeTwoDecoderFanProgram.mapFirst StripInput)

end SymPlGH.Record
