module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalDescending
public import SymPlGH.Problem.CaiChen.CaiChenCompletedPacketRecordPriorShape

/-!
# Physical lower-frame printer from one completed packet record

The stored tagged entries are filtered to occupied classes, then to
classes whose representative vector survives exact summation. Their
frames are unioned before dropping the final coordinate. All four
operations are standard structured programs on the record's public
encoding.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Filter empty tagged class frames and erase their numeric tags,
reading the already stored entry family. -/
noncomputable def taggedNonemptyPacketsProgram
    {d : ℕ} (P : Presentation d) :
    Program (List (SplitLocalClassEntry P))
      (List (List P.K × SplitLocalClassState d))
      (listBitEncoding (splitLocalClassEntryEncoding P))
      (listBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (splitLocalClassStateEncoding d))) := by
  let FinEnc := finBitEncoding d
  let FieldRow := listBitEncoding P.bitEncoding
  let Word := listBitEncoding (finBitEncoding d)
  let Rows := listBitEncoding Word
  let PacketEnc := prodBitEncoding FieldRow
    (splitLocalClassStateEncoding d)
  let In := splitLocalClassEntryEncoding P
  let packet : Program (SplitLocalClassEntry P)
      (List P.K × SplitLocalClassState d)
      In PacketEnc :=
    projectSecond FinEnc PacketEnc
  let state : Program (SplitLocalClassEntry P)
      (SplitLocalClassState d)
      In (splitLocalClassStateEncoding d) :=
    (projectSecond FieldRow
      (splitLocalClassStateEncoding d)).comp packet
  let frameRows : Program (SplitLocalClassEntry P)
      (List (List (Fin d))) In Rows :=
    (projectSecond (listBitEncoding unitBitEncoding)
      Rows).comp state
  let first : Program (SplitLocalClassEntry P)
      (Option (List (Fin d))) In
      (optionBitEncoding Word) :=
    (selectOptionalFramedList Word).comp
      ((constant In natBitEncoding 0).fanout frameRows)
  let nonempty : Program (SplitLocalClassEntry P) Bool
      In boolBitEncoding :=
    (optionIsSome Word).comp first
  exact (mapFramedList packet).comp
    (filterFramedList nonempty)

/-- The tagged packets program keeps the nonempty packets of the entries, with their tags. -/
@[simp] theorem taggedNonemptyPacketsProgram_run
    {d : ℕ} (P : Presentation d)
    (entries : List (SplitLocalClassEntry P)) :
    (taggedNonemptyPacketsProgram P).run entries =
      ((entries.filter fun entry =>
        !entry.2.2.2.isEmpty).map Prod.snd) := by
  simp only [taggedNonemptyPacketsProgram,
    Program.comp_run, mapFramedList_run,
    filterFramedList_run]
  congr 1
  apply List.filter_congr
  intro entry _
  simp [Program.comp_run, Program.fanout_run,
    projectSecond_run, constant_run,
    selectOptionalFramedList_run, optionIsSome_run]
  cases entry.2.2.2 <;> rfl

/-- Read the completed record and print the next lower marginal's
candidate row-support frame. -/
noncomputable def packetRecordDescendingFrameProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (OriginalMarginalPacketRecord P L)
      (List (List (Fin d)))
      (originalMarginalPacketRecordEncoding P L)
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) := by
  let Entries := listBitEncoding
    (splitLocalClassEntryEncoding P)
  let Physical := originalMarginalPhysicalRecordEncoding P L
  let Source := originalRaySourceEncoding P L
  let State := splitLocalClassStateEncoding d
  let Cache := splitLocalClassCacheEncoding d
  let Tail := prodBitEncoding State Cache
  let Markers := listBitEncoding unitBitEncoding
  let Rows := listBitEncoding
    (listBitEncoding (finBitEncoding d))
  let In := originalMarginalPacketRecordEncoding P L
  let physical : Program _ _ In Physical :=
    projectFirst Physical Entries
  let entries : Program _ _ In Entries :=
    projectSecond Physical Entries
  let tail : Program _ _ In Tail :=
    (projectSecond Source Tail).comp physical
  let state : Program _ _ In State :=
    (projectFirst State Cache).comp tail
  let markers : Program _ _ In Markers :=
    (projectFirst Markers Rows).comp state
  let occupied := (taggedNonemptyPacketsProgram P).comp
    entries
  let selected := (survivingClassStatesProgram P).comp
    occupied
  let union := (unionExpandedFrameProgram d fallback
    operation).comp (markers.fanout selected)
  exact (malTsevDropLastFrameProgram d).comp union

/-- The descending frame program computes the descending frame. -/
@[simp] theorem packetRecordDescendingFrameProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (record : OriginalMarginalPacketRecord P L) :
    (packetRecordDescendingFrameProgram P L fallback
      operation).run record =
    (malTsevDropLastFrameProgram d).run
      ((unionExpandedFrameProgram d fallback operation).run
        (record.1.2.1.1,
          (survivingClassStatesProgram P).run
            ((taggedNonemptyPacketsProgram P).run record.2))) := by
  rfl

/-- The record reader's occupied packets are precisely the occupied
packets printed by the original split constructor. -/
theorem completedHigherPacketRecordProgram_descendingFrame_eq_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (retained : SplitLocalClassRetained P L scalar) :
    (packetRecordDescendingFrameProgram P L fallback
      operation).run
        ((completedHigherPacketRecordProgram P L scalar
          fallback operation reset).run retained) =
    (malTsevDropLastFrameProgram d).run
      ((unionExpandedFrameProgram d fallback operation).run
        (retained.2.1.1,
          (survivingClassStatesProgram P).run
            ((originalMarginalHigherNonemptyPacketsProgramAt
              P L scalar fallback operation reset).run
                retained))) := by
  rw [packetRecordDescendingFrameProgram_run,
    completedHigherPacketRecordProgram_run,
    originalMarginalHigherNonemptyPacketsProgram_at_run,
    taggedNonemptyPacketsProgram_run]

/-- Under the checked one-class frame bounds, the projected lower
frame has a direct row bound in the current split arity. Empty and
cancelled classes are discarded before this bound is applied. -/
theorem packetRecordDescendingFrameProgram_length_le_priorShape
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (record : OriginalMarginalPacketRecord P L)
    (n : ℕ)
    (hmarkers : record.1.2.1.1.length = n)
    (hentries : record.2.length ≤ d)
    (hentryRows : ∀ entry ∈ record.2,
      entry.2.2.2.length ≤ n * d + n * d * d) :
    ((packetRecordDescendingFrameProgram P L fallback
      operation).run record).length ≤
        expandedAmbientFrameRowBudget d n := by
  let packets := (taggedNonemptyPacketsProgram P).run record.2
  let states := (survivingClassStatesProgram P).run packets
  have hpacketCount : packets.length ≤ d := by
    dsimp only [packets]
    rw [taggedNonemptyPacketsProgram_run]
    simpa only [List.length_map] using
      (List.length_filter_le
        (fun entry : SplitLocalClassEntry P =>
          !entry.2.2.2.isEmpty) record.2).trans hentries
  have hstateCount : states.length ≤ d := by
    dsimp only [states]
    rw [survivingClassStatesProgram_run]
    simpa only [List.length_map] using
      (List.length_filter_le
        (fun packet : List P.K × SplitLocalClassState d =>
          (fieldValueNonzeroProgram P).run packet.1.sum)
        packets).trans hpacketCount
  have hstateRows : ∀ state ∈ states,
      state.2.length ≤ n * d + n * d * d := by
    intro state hstate
    obtain ⟨packet, hpacket, hpacketState, _⟩ :=
      (mem_survivingClassStatesProgram_iff P
        packets state).mp hstate
    dsimp only [packets] at hpacket
    rw [taggedNonemptyPacketsProgram_run] at hpacket
    obtain ⟨entry, hentryFiltered, hpacketEq⟩ :=
      List.mem_map.mp hpacket
    have hentry : entry ∈ record.2 :=
      List.mem_of_mem_filter hentryFiltered
    have hbound := hentryRows entry hentry
    simpa [← hpacketState, ← hpacketEq] using hbound
  rw [packetRecordDescendingFrameProgram_run,
    malTsevDropLastFrameProgram_run,
    unionExpandedFrameProgram_run, List.length_map]
  exact unionExpandedFrameRows_length_le_priorShape
    d fallback operation n record.1.2.1.1 states
      hmarkers hstateCount hstateRows


end SymPlGH.Problem.CaiChen
