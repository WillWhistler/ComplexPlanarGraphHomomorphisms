module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFoldPaths
public import SymPlGH.Problem.PhysicalCopyFanTapePayment

/-!
# Follow the actual fan list on one placed grouped DAG

Every prefix keeps the numbered aliases and both original group
handles. The subsequent fan sees the decoder path already written
for its arm, with the original path still a prefix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev BlackFanClock := FieldedCheckerboardStep × (RootRoster × ℕ)
abbrev fanInput (clock : BlackFanClock) (command : BlackBigonStackFanCommand) : BlackBigonOneStripFanInput :=
  ((command.1.1,clock.2.1),clock.1,clock.2.2)

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {grouped : WordDag ℕ n} {ports : ℕ → PortRow R}

attribute [local irreducible] blackBigonStackFanStepProgram blackBigonOneStripFanProgram
  blackBigonOneStripDecoderFanProgram blackBigonOneStripCornerFanProgram decoderFanStripReplayProgram

/-- The chosen occupied flow of the original measured fan.
All three addresses lie in the already printed grouped registry. -/
structure PlacedCopyFanVisit (physical : List DecoratedRootSlot) (registry : List ℕ)
    (directory : ℕ → NativeArchivedHostStrip grouped ports sources one) (command : BlackBigonStackFanCommand) where
  sourceFits : command.1.2.1 < registry.length
  lastFits : command.1.2.2+1 < registry.length
  lower : (directory command.1.2.1).Carrier
  upper : (directory command.1.2.1).Carrier
  firstAlias : directory command.1.2.2 = (directory command.1.2.1).withEnds (directory command.1.2.1).target lower
  lastAlias : directory (command.1.2.2+1) = (directory command.1.2.1).withEnds upper (directory command.1.2.1).source
  flow : Fin (physical.length+1) → (directory command.1.2.1).Carrier
  starts : flow 0 = upper
  ends : flow (Fin.last (physical.length)) = lower
  distinct : physical.Nodup

/-- A fan visit placed on the grouped word program. -/
abbrev BlackBigonFanPlacedVisit (clock : BlackFanClock) (registry : List ℕ)
    (directory : ℕ → NativeArchivedHostStrip grouped ports sources one) (command : BlackBigonStackFanCommand) :=
  PlacedCopyFanVisit (blackBigonOneStripFanProgram.run (fanInput clock command)) registry directory command

/-- One checked prefix of the fan writer, measured against the
unchanged grouped handles and its original decoder paths. -/
structure BlackBigonFanStateRead (initial : BlackBigonStackFanCarry)
    (original : ℕ → NativeArchivedHostStrip grouped ports sources one) (cuts : ℕ) where
  carry : BlackBigonStackFanCarry
  extended : WordDag.Extension grouped
  directory : ℕ → NativeArchivedHostStrip extended.dag ports sources one
  words : carry.1.1 = extended.dag.addressedWord
  retainedWords : grouped.addressedWord <+: carry.1.1
  retainedRegistry : initial.2.2 <+: carry.2.2
  originalReads : ∀ i < initial.2.2.length, directory i = (original i).extendWordTable extended
  registered : ∀ i < carry.2.2.length, carry.2.2[i]? = some (directory i).wordAddress.val
  retainedPaths : ∀ id, initial.2.1.read id <+: carry.2.1.read id
  aligned : carry.2.1.1.length = carry.2.1.2.length
  keptWidth : carry.1.2.length = initial.1.2.length
  cornerFits : ∀ i ∈ carry.1.2, i < extended.size
  births : ℕ
  trace : WordDag.EditTrace ℕ extended.dag births cuts

namespace BlackBigonFanStateRead

variable {initial : BlackBigonStackFanCarry} {original : ℕ → NativeArchivedHostStrip grouped ports sources one}
  {cuts : ℕ}

/-- The first mutable fan state is the already compiled grouped tape. -/
def initialState (words : initial.1.1 = grouped.addressedWord)
    (registered : ∀ i < initial.2.2.length, initial.2.2[i]? = some (original i).wordAddress.val)
    (aligned : initial.2.1.1.length = initial.2.1.2.length) (fits : ∀ i ∈ initial.1.2, i < n)
    {births : ℕ} (trace : WordDag.EditTrace ℕ grouped births cuts) : BlackBigonFanStateRead initial original cuts where
  carry := initial
  extended := WordDag.Extension.initial grouped
  directory := original
  words := words
  retainedWords := words.symm ▸ List.prefix_rfl
  retainedRegistry := List.prefix_rfl
  originalReads := fun _ _ => rfl
  registered := registered
  retainedPaths := fun _ => List.prefix_rfl
  aligned := aligned
  keptWidth := rfl
  cornerFits := fits
  births := births
  trace := trace

private def wordExtension {n₀ : ℕ} {d₀ : WordDag ℕ n₀} (prior : WordDag.Extension d₀)
    (source : Fin prior.size) (after : WordDag.Extension (prior.dag.push (.dual source))) : WordDag.Extension d₀ :=
  ⟨after.size,after.dag,prior.grows.trans ((Nat.le_succ _).trans after.grows),fun i => by
    have offset : i.castLE (prior.grows.trans ((Nat.le_succ _).trans after.grows)) =
        (i.castLE prior.grows).castSucc.castLE after.grows := Fin.ext rfl
    rw [offset,after.keeps,WordDag.read_push_castSucc,prior.keeps]⟩

/-- Each literal registered strip reads its complete native packet
at the handle stored in the current typed word tape. -/
def TapePaid (state : BlackBigonFanStateRead initial original cuts)
    (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
    (letter : ℕ → NativeSourceOneSegment sources one) : Prop :=
  ∀ i < state.carry.2.2.length,
    (NativeSourceOneSegment.tape L V letter state.extended.dag).get (state.directory i).wordAddress =
      (state.directory i).sourceOneSegment

set_option maxRecDepth 2900 in
/-- Apply the next actual fan on this step's current word and path
rows. The same typed result also preserves native tape payment. -/
theorem stepOn_withTapePayment (state : BlackBigonFanStateRead initial original cuts)
    (select : PhysicalCopyFanSelector) (clock : CopyFanClock) (command : BlackBigonStackFanCommand)
    (visit : PlacedCopyFanVisit (select.run (clock,command.1.1)) initial.2.2 original command)
    (cover : ∀ flag ∈ ((select.run (clock,command.1.1)).filter (fun p => !p.1)).map Prod.snd,
      flag < initial.1.2.length) :
    let physical := select.run (clock,command.1.1)
    ∃ (after : BlackBigonFanStateRead initial original cuts) (out : BlackBigonSeamFanReplayOutput),
      (copyFanStepReadProgram (physicalCopyFanClockReplayProgram select)).run ((clock, some state.carry), command) =
          some out ∧
      after.carry = (out.1,out.2.1) ∧
      after.extended.size = state.extended.size+1+((physical.filter (fun p => !p.1)).map Prod.snd).length ∧
      after.carry.2.2.length = state.carry.2.2.length+physical.length ∧
      ∀ (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
        (letter : ℕ → NativeSourceOneSegment sources one),
        state.TapePaid L V letter → after.TapePaid L V letter := by
  intro physical
  let source := command.1.2.1
  let first := command.1.2.2
  let oldDiagram := state.extended.dag
  let oldStrip := state.directory source
  have atSource : state.directory source = (original source).extendWordTable state.extended :=
    state.originalReads _ visit.sourceFits
  have fits : source < state.carry.2.2.length := visit.sourceFits.trans_le state.retainedRegistry.length_le
  have endFits : first+1 < state.carry.2.2.length := visit.lastFits.trans_le state.retainedRegistry.length_le
  have ready (strip : NativeArchivedHostStrip oldDiagram ports sources one)
      (read : strip = (original source).extendWordTable state.extended) :
      ∃ (u v : strip.Carrier) (flow : Fin (physical.length+1) → strip.Carrier),
        state.directory
            first = strip.withEnds strip.target u ∧ state.directory (first+1) = strip.withEnds v strip.source ∧
        flow 0 = v ∧ flow (Fin.last physical.length) = u := by
    subst strip
    have before : first < initial.2.2.length := Nat.lt_of_succ_lt visit.lastFits
    refine ⟨visit.lower,visit.upper,visit.flow,?_,?_,visit.starts,visit.ends⟩
    · exact (state.originalReads _ before).trans (congrArg (fun strip => strip.extendWordTable state.extended)
        visit.firstAlias)
    · exact (state.originalReads _ visit.lastFits).trans
        (congrArg (fun strip => strip.extendWordTable state.extended) visit.lastAlias)
  obtain ⟨u,v,flow,left,right,starts,ends⟩ := ready oldStrip atSource
  let corners := (physical.filter (fun p => !p.1)).map Prod.snd
  have oldCover : ∀ flag ∈ corners, flag < state.carry.1.2.length := by
    rw [state.keptWidth]
    exact cover
  obtain ⟨out,ext,read,written,table,width,dualPrefix,oldSize,untouched,⟨trace⟩,retainedRegistry,registrySize,
    newAligned,newRegistered,old_read,_,_,_,decoderRows,cornerRows⟩ := physicalCopyFanReplayProgram_reads state.trace
    state.directory physical command.1.1 command.1.2 state.carry.1.2 state.carry.2.2
    state.carry.2.1 command.2 state.registered fits endFits state.cornerFits oldCover state.aligned
    u v left right flow starts ends visit.distinct
  let carry : BlackBigonStackFanCarry := (out.1,out.2.1)
  let extended := wordExtension state.extended oldStrip.wordAddress ext
  let receipt : BlackBigonStripReceipt := (command.1.1,state.carry.2.2,source,first,first+1)
  have compile : (copyFanStepReadProgram (physicalCopyFanClockReplayProgram select)).run
      ((clock,some state.carry),command) = some out := by
    rw [copyFanStepReadProgram_run,Option.bind_some]
    change (physicalCopyFanClockReplayProgram select).run (clock,receipt,state.carry.1,state.carry.2.1,command.2) = _
    rw [physicalCopyFanClockReplayProgram_run,state.words]
    exact written
  have previousWords : state.carry.1.1 <+: carry.1.1 := by
    change state.carry.1.1 <+: out.1.1
    rw [state.words]
    apply List.IsPrefix.trans _ dualPrefix
    rw [WordDag.addressedWord_push]
    exact List.prefix_append _ _
  have boundCorner : ∀ handle ∈ carry.1.2, handle < extended.size := by
    intro handle member
    have here : handle ∈ out.1.2 := member
    obtain ⟨i,on_row⟩ := List.mem_iff_get.mp here
    have readAt : out.1.2[i.val]? = some handle := by
      rw [List.getElem?_eq_getElem i.isLt]
      exact congrArg some on_row
    by_cases active : i.val ∈ corners
    · obtain ⟨j,correct⟩ := List.mem_iff_get.mp active
      obtain ⟨_,fresh,_,_,_,_,_,_,freshAt,_,_⟩ := cornerRows j
      change out.1.2[corners.get j]? = some fresh.val at freshAt
      rw [correct,readAt,Option.some.injEq] at freshAt
      exact freshAt.symm ▸ fresh.isLt
    · have previous := untouched i.val active
      rw [readAt] at previous
      exact (state.cornerFits handle (List.mem_of_getElem? previous.symm)).trans_le ((Nat.le_succ _).trans ext.grows)
  have existingPaths : ∀ id, state.carry.2.1.read id <+: carry.2.1.read id := by
    have decoderDistinct : ((physical.filter Prod.fst).map Prod.snd).Nodup :=
      List.Nodup.map_on (fun a x b y same =>
        Prod.ext ((List.mem_filter.mp x).2.trans (List.mem_filter.mp y).2.symm) same) (visit.distinct.filter _)
    exact (physicalCopyFanReplayProgram_decoderPaths physical receipt (oldDiagram.addressedWord,state.carry.1.2)
      state.carry.2.1 command.2 out written state.aligned decoderDistinct).2.2.2
  have oldAlias (i : ℕ) (inside : i < initial.2.2.length) : read i = (original i).extendWordTable extended := by
    rw [old_read _ (inside.trans_le state.retainedRegistry.length_le),state.originalReads _ inside]
    cases original i
    rfl
  refine ⟨⟨carry,extended,read,table,state.retainedWords.trans previousWords,
    state.retainedRegistry.trans retainedRegistry,oldAlias,newRegistered,
    fun i => (state.retainedPaths i).trans (existingPaths i),newAligned,
    oldSize.trans state.keptWidth,boundCorner,_,trace⟩,out,compile,rfl,width,registrySize,?_⟩
  intro L V letter entered
  apply physicalCopyFan_registryPaid L V letter state.directory state.carry.2.2 out.2.1.2 physical source fits
    ext read (table ▸ dualPrefix) entered registrySize old_read
  · intro j
    obtain ⟨p,_,_,_,along⟩ := decoderRows j
    exact ⟨flow p.succ,flow p.castSucc,along⟩
  · intro j
    obtain ⟨p,_,_,_,_,_,_,_,_,along,_⟩ := cornerRows j
    exact ⟨flow p.succ,flow p.castSucc,along⟩

/-- The black-bigon step is the shared placed COPY replay with its
measured contour and original live flag filter. -/
theorem step_withTapePayment (state : BlackBigonFanStateRead initial original cuts) (clock : BlackFanClock)
    (command : BlackBigonStackFanCommand) (visit : BlackBigonFanPlacedVisit clock initial.2.2 original command)
    (cover : ∀ flag ∈ clock.1.1.2.map Prod.fst, flag < initial.1.2.length) :
    ∃ after : BlackBigonFanStateRead initial original cuts,
      blackBigonStackFanStepProgram.run ((clock,some state.carry),command) = (clock,some after.carry) ∧
      after.extended.size = state.extended.size+1+(blackBigonOneStripCornerFanProgram.run
          (fanInput clock command)).length ∧
      after.carry.2.2.length = state.carry.2.2.length+(blackBigonOneStripFanProgram.run (fanInput clock command)).length
          ∧
    ∀ (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
      (letter : ℕ → NativeSourceOneSegment sources one),
      state.TapePaid L V letter → after.TapePaid L V letter := by
  have physical := blackBigonCopyFanSelector_run clock command.1.1
  have marks := blackBigonOneStripCornerFanProgram_run (fanInput clock command)
  have seen : ∀ flag ∈ ((blackBigonCopyFanSelector.run (clock,command.1.1)).filter (fun p => !p.1)).map Prod.snd,
      flag < initial.1.2.length := by
    first | rw [physical,← marks] | (rw [physical]; dsimp only; rw [← marks])
    intro flag used
    exact cover flag (blackBigonOneStripCornerFanProgram_isBlack command.1.1 clock.2.1 clock.1 clock.2.2 used)
  obtain ⟨after,out,compiled,carried,wordCount,stripCount,preserved⟩ :=
    state.stepOn_withTapePayment blackBigonCopyFanSelector clock command visit seen
  refine ⟨after,?_,?_,?_,preserved⟩
  · rw [blackBigonStackFanStepProgram_run,Option.bind_some]
    rw [copyFanStepReadProgram_run,Option.bind_some,← blackBigonSeamFanReplayProgram_eq_physical] at compiled
    dsimp only at compiled ⊢
    rw [compiled,Option.map_some,carried]
  · first | rw [physical,← marks] at wordCount | (rw [physical] at wordCount; dsimp only at wordCount; rw [← marks] at wordCount)
    exact wordCount
  · rw [physical] at stripCount
    exact stripCount

/-- Read a single measured step on its typed COPY state. -/
theorem step (state : BlackBigonFanStateRead initial original cuts) (clock : BlackFanClock)
    (command : BlackBigonStackFanCommand) (visit : BlackBigonFanPlacedVisit clock initial.2.2 original command)
    (cover : ∀ flag ∈ clock.1.1.2.map Prod.fst, flag < initial.1.2.length) :
    ∃ after : BlackBigonFanStateRead initial original cuts,
      blackBigonStackFanStepProgram.run ((clock,some state.carry),command) = (clock,some after.carry) ∧
      after.extended.size = state.extended.size+1+(blackBigonOneStripCornerFanProgram.run
          (fanInput clock command)).length ∧
      after.carry.2.2.length = state.carry.2.2.length+(blackBigonOneStripFanProgram.run
          (fanInput clock command)).length := by
  obtain ⟨after,run,words,registry,_⟩ := state.step_withTapePayment clock command visit cover
  exact ⟨after,run,words,registry⟩

end BlackBigonFanStateRead
end SymPlGH.Record
