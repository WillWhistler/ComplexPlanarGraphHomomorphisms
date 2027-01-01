module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayTerminalRead

/-!
# Type both word handles printed by terminal grouping
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

private theorem fringeReplay_moveBounds {before after : FringeWord} {moves : List (ℕ × ℕ)}
    (replay : FringeReplay moves before after) (limit : ℕ)
    (fits : ∀ entry ∈ before, entry.2 < limit) :
    ∀ move ∈ moves, move.1 < limit ∧ move.2 < limit := by
  induction replay with
  | nil =>
    intro move used
    exact (List.not_mem_nil used).elim
  | @cons head rest old middle _ changeStep _ ih =>
    obtain ⟨start,tail,oldOrder,newOrder⟩ := changeStep
    intro move used
    rcases List.mem_cons.mp used with hit | later
    · subst move
      constructor
      · exact fits (false,head.1) (by simp [oldOrder])
      · exact fits (true,head.2) (by simp [oldOrder])
    · apply ih _ move later
      intro entry seen
      apply fits
      rw [oldOrder]
      simpa only [newOrder, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_comm, or_left_comm,
          or_assoc] using seen

private theorem groupedFringeWordProgram_typed {n : ℕ} (words : WordDag ℕ n)
    (empty : Fin n) (directory : List ℕ) (fits : ∀ i ∈ directory, i < n) (members : List ℕ) :
    ∃ (next : WordDag.Extension words) (root : Fin next.size),
      groupedFringeWordProgram.run ((words.addressedWord,empty.val),directory,members) =
        (next.dag.addressedWord,root.val) ∧
      words.addressedWord <+: next.dag.addressedWord := by
  let index (i : ℕ) : Fin n := ⟨directory[i]?.getD 0,by
    cases found : directory[i]? with
    | none => exact Nat.zero_lt_of_lt empty.isLt
    | some address => exact fits address (List.mem_of_getElem? found)⟩
  let selected := members.map index
  let next := words.groupedRoot empty selected
  refine ⟨next.1,next.2,?_,words.groupedRoot_addressedWord_prefix empty selected⟩
  rw [groupedFringeWordProgram_run]
  have names : selected.map Fin.val = members.map (fun i => directory[i]?.getD 0) := by
    simp only [selected,List.map_map,Function.comp_def,index]
  rw [← names]
  exact words.groupedWordProgram_exact empty selected

attribute [local irreducible] checkerboardReplayClosedFoldReadProgram terminalProjectedLiveGroupingProgram
  terminalProjectedGroupingProgram archivedHostGroupedProgram sortedFringeGroupedStateProgram
  bothFringeGroupRootsProgram groupedFringeWordProgram archivedHostLeafWordTapeProgram fringeWordReplayTapeProgram

private theorem sortedFringeGroupedStateProgram_typed {n : ℕ} (words : WordDag ℕ n)
    (empty : Fin n) (directory : List ℕ) (fits : ∀ i ∈ directory, i < n) (sites : FringeWord)
    (named : ∀ site ∈ sites, site.2 < directory.length) :
    let sorted := sortFringes sites
    ∃ (m : ℕ) (after : WordDag ℕ m) (left right : Fin m) (updated : List ℕ),
      sortedFringeGroupedStateProgram.run ((words.addressedWord,empty.val),directory,sorted) =
        ((after.addressedWord,left.val,right.val),updated) ∧
      words.addressedWord <+: after.addressedWord := by
  intro sorted
  have moves := fringeReplay_moveBounds (sortFringes_replays sites) directory.length named
  obtain ⟨width,middle,updated,replayed,_,_,bounded,_⟩ :=
    words.fringeWordReplayPrefix_exact directory fits sorted.2 moves
  have run := (words.fringeWordReplayTapeProgram_exact directory fits sorted.2 moves).trans replayed
  have kept := (words.fringeWordReplayTape_preserves directory fits sorted.2 moves).1
  change words.addressedWord <+: (fringeWordReplayTapeProgram.run ((words.addressedWord,directory),sorted.2)).1 at kept
  rw [run] at kept
  have grows : n ≤ width := by
    simpa only [WordDag.addressedWord_length] using kept.length_le
  let middleEmpty := empty.castLE grows
  obtain ⟨first,left,printedLeft,leftPrefix⟩ :=
    groupedFringeWordProgram_typed middle middleEmpty updated bounded sorted.1.1
  obtain ⟨last,right,printedRight,rightPrefix⟩ :=
    groupedFringeWordProgram_typed first.dag (middleEmpty.castLE first.grows) updated
      (fun address present => (bounded address present).trans_le first.grows) sorted.1.2
  refine ⟨last.size,last.dag,left.castLE last.grows,right,updated,?_,kept.trans (leftPrefix.trans rightPrefix)⟩
  rw [sortedFringeGroupedStateProgram_run,run,bothFringeGroupRootsProgram_run]
  change (((groupedFringeWordProgram.run (((groupedFringeWordProgram.run
      ((middle.addressedWord,middleEmpty.val),updated,sorted.1.1)).1,middleEmpty.val),updated,sorted.1.2)).1,
    (groupedFringeWordProgram.run ((middle.addressedWord,middleEmpty.val),updated,sorted.1.1)).2,
    (groupedFringeWordProgram.run (((groupedFringeWordProgram.run
      ((middle.addressedWord, middleEmpty.val), updated, sorted.1.1)).1, middleEmpty.val), updated, sorted.1.2)).2),
          updated) = _
  rw [printedLeft]
  exact congrArg (fun result : GroupedWordState => ((result.1,left.val,result.2),updated)) printedRight

set_option maxRecDepth 2350 in
private theorem archivedHostGroupedProgram_typed {n : ℕ} (words : WordDag ℕ n) (empty : Fin n)
    (roots strips : List ℕ) (fit : ∀ i ∈ roots ++ strips, i < n) (host : SavedHostTree)
    (named : ∀ leaf ∈ host.fringePaths,
      leaf.1.1 < roots.length ∧ ∀ i ∈ leaf.2, i < strips.length) :
    let vacant : SavedHostTree := .leaf none []
    ∃ (m : ℕ) (after : WordDag ℕ m) (left right : Fin m) (updated : List ℕ),
      archivedHostGroupedProgram.run (((words.addressedWord,empty.val),roots,strips),host.postorder,vacant.postorder) =
        ((after.addressedWord,left.val,right.val),updated) ∧
      words.addressedWord <+: after.addressedWord := by
  intro vacant
  let paths := host.fringePaths
  obtain ⟨width,middle,updated,opened,growth,kept,count,bounded,_⟩ :=
    archivedHostLeafWordTapeProgram_exact words roots strips fit paths named
  let sites := paths.map archivedHostLeafPathKey
  have available : ∀ site ∈ sites, site.2 < updated.length := by
    intro site listed
    obtain ⟨leaf,seen,rfl⟩ := List.mem_map.mp listed
    rw [count]
    exact (named leaf seen).1
  obtain ⟨m,after,left,right,final,grouped,retained⟩ :=
    sortedFringeGroupedStateProgram_typed middle (empty.castLE (growth.symm ▸ Nat.le_add_right n _))
      updated bounded sites available
  refine ⟨m,after,left,right,final,?_,kept.trans retained⟩
  rw [archivedHostGroupedProgram_run,sortOpenedHostFringesProgram_exact]
  have noFringes : vacant.fringePaths = [] := rfl
  simp only [noFringes,List.append_nil]
  change sortedFringeGroupedStateProgram.run ((((archivedHostLeafWordTapeProgram.run
    ((words.addressedWord,roots),strips,paths)).1,empty.val),
      (archivedHostLeafWordTapeProgram.run ((words.addressedWord,roots),strips,paths)).2,sortFringes sites)) = _
  rw [opened]
  exact grouped

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

set_option maxRecDepth 2400 in
/-- At closure the numbered host word has two typed root handles
in one extension of the incoming addressed tape. -/
theorem checkerboardReplayClosedFoldReadProgram_typed (state : CheckerboardReplayState G k)
    (step : FieldedCheckerboardStep) {n : ℕ} (words : WordDag ℕ n) (empty : Fin n)
    (typed : state.words = (words.addressedWord,empty.val))
    (fit : ∀ i ∈ state.boundHosts.1.1.1 ++ state.registry, i < n) (host : SavedHostTree) :
    let out := checkerboardReplayClosedFoldReadProgram.run (state,step)
    out.2.2.2.2 = host.postorder →
    (∀ leaf ∈ host.fringePaths,
      leaf.1.1 < state.boundHosts.1.1.1.length ∧ ∀ strip ∈ leaf.2, strip < state.registry.length) →
    ∃ (m : ℕ) (after : WordDag ℕ m) (left right : Fin m),
      out.1 = after.addressedWord ∧ out.2.2.1 = (left.val,right.val) ∧
      words.addressedWord <+: after.addressedWord := by
  intro out hostRead named
  let input := state.terminalInput step
  let base := originalProjectedHostMark (foldedWhiteStepSlotsProgram.run step).1
  let owner := projectedLiveHostIndexProgram.run (input.2.2,base)
  let row := ((projectedLiveHostTapesProgram.run input.2.2)[owner]?).getD []
  let prepared := (projectedHostSubstituteRootsProgram terminalProjectedRootInputBits
    terminalProjectedRootTapeProgram).run (input.2.1,row)
  let grouped := terminalProjectedGroupingProgram.run ((state.words,state.registry),input.2.1,row)
  let vacant : SavedHostTree := .leaf none []
  let roots := state.boundHosts.1.1.1
  have run : out = (grouped.1.1,owner,grouped.1.2,grouped.2,prepared) := by
    have selected : terminalProjectedLiveGroupingProgram.run input = (owner,grouped) :=
      terminalProjectedLiveGroupingProgram_run state.words state.registry input.2.1 input.2.2.1 input.2.2.2
    dsimp only [out]
    rw [checkerboardReplayClosedFoldReadProgram_run,selected]
  have tape : prepared = host.postorder :=
    (congrArg (fun receipt : AddressedWord × CheckerboardReplayTerminalReceipt => receipt.2.2.2.2) run).symm.trans
        hostRead
  obtain ⟨m,after,left,right,updated,printed,retained⟩ :=
    archivedHostGroupedProgram_typed words empty roots state.registry fit host named
  have groupRead : grouped = ((after.addressedWord,left.val,right.val),updated) := by
    dsimp only [grouped]
    rw [terminalProjectedGroupingProgram_run,typed]
    change archivedHostGroupedProgram.run
      (((words.addressedWord,empty.val),roots,state.registry),prepared,vacant.postorder) = _
    rw [tape]
    exact printed
  refine ⟨m,after,left,right,?_,?_,retained⟩
  · exact (congrArg Prod.fst run).trans (congrArg (fun group => group.1.1) groupRead)
  · exact (congrArg (fun receipt : AddressedWord × CheckerboardReplayTerminalReceipt => receipt.2.2.1) run).trans
      (congrArg (fun group => group.1.2) groupRead)

end SymPlGH.Record
