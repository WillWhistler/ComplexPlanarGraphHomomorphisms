module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayTerminalRead
public import SymPlGH.Problem.White.WhiteBigonProjectedFaceRoster
public import SymPlGH.Problem.Terminal.TerminalProjectedMarks
public import SymPlGH.Problem.Terminal.TerminalProjectedStripReads
public import SymPlGH.Problem.Terminal.TerminalNumberedCopyReads
public import SymPlGH.Problem.Live.LiveRootBank
public import SymPlGH.Problem.CopyFanPathsBound

/-!
# Read the terminal paths from the reached live host and root bank
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree

private theorem strip_in_recorded_path (path : List ℕ) (i : ℕ) (hints : List Unit)
    (read : (.inr (.inl (i,hints)) : ArchivedHostToken) ∈ archivedHostStripTokens path) :
    i ∈ path := by
  obtain ⟨strip,used,equal⟩ := List.mem_map.mp read
  have name : strip = i := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj equal))
  exact name ▸ used

private theorem copiedRootLocalInstructions_stripsBelow {storage : HostOccurrenceStorage}
    (root : List DecoratedRootSlot) (site : CheckerboardSocketPair) (shore : Bool)
    (ports : List (SavedRootCopyPort storage)) (outer : List ℕ)
    (labels : ports.map (fun p => p.fringe.1) = copiedRootDecoderNames root site)
    (shores : ∀ p ∈ ports, p.fringe.2.1 = shore) (limit : ℕ)
    (inside : ∀ p ∈ ports, ∀ i ∈ p.strips, i < limit) (outside : ∀ i ∈ outer, i < limit) :
    ArchivedHostLiteralStripsBelow limit
      (SavedHostSlotPlacement.copiedRoot site shore ports labels shores outer).localInstructions := by
  intro i hints printed
  change (.inl (.inr (.inl (i,hints))) : ArchivedHostLocalInstruction) ∈
    ((ports.flatMap (fun p => .inl (some p.fringe,[]) :: archivedHostStripTokens p.strips)) ++
      archivedHostProductTail ports.length ++ archivedHostStripTokens outer).map Sum.inl at printed
  obtain ⟨token,present,shape⟩ := List.mem_map.mp printed
  have same : token = (.inr (.inl (i,hints)) : ArchivedHostToken) := Sum.inl.inj shape
  subst token
  rcases List.mem_append.mp present with body | tail
  · rcases List.mem_append.mp body with legs | units
    · obtain ⟨port,atRoot,used⟩ := List.mem_flatMap.mp legs
      rcases List.mem_cons.mp used with impossible | strip
      · cases impossible
      · exact inside port atRoot i (strip_in_recorded_path _ _ _ strip)
    · rcases List.mem_cons.mp units with impossible | factors
      · cases impossible
      · have impossible := (List.mem_replicate.mp factors).2
        cases impossible
  · exact outside i (strip_in_recorded_path _ _ _ tail)

private theorem exists_copiedRootLayoutProgram_boundedPlacement (storage : HostOccurrenceStorage)
    (root : List DecoratedRootSlot) (site : CheckerboardSocketPair) (shore : Bool)
    (paths : DecoderStripPaths) (outer : List ℕ) (limit : ℕ)
    (bound : ∀ id ∈ copiedRootDecoderNames root site, ∃ word, storage.1.read id = some (shore,word))
    (inside : paths.StripsBelow limit) (outside : ∀ i ∈ outer, i < limit)
    (owners : ℕ → SavedHostTree) :
    ∃ (p : SavedHostSlotPlacement storage root (corner site,none)),
      copiedRootLayoutProgram.run ((storage.1,paths),(root,site),outer) = p.localSlotCode ∧
      ArchivedHostLiteralStripsBelow limit ((p.openWithOwners owners).postorder.map Sum.inl) := by
  let names := copiedRootDecoderNames root site
  let port (id : {i // i ∈ names}) : SavedRootCopyPort storage :=
    ⟨(id.val,(storage.1.read id.val).getD (shore,0)),paths.read id.val,by
      obtain ⟨word,found⟩ := bound id.val id.property
      rw [found,Option.getD_some]⟩
  let ports := names.attach.map port
  have order : ports.map (fun p => p.fringe.1) = names := by
    rw [List.map_map]
    exact List.unattach_attach
  have shores : ∀ p ∈ ports, p.fringe.2.1 = shore := by
    intro p used
    obtain ⟨id,_,rfl⟩ := List.mem_map.mp used
    obtain ⟨word,found⟩ := bound id.val id.property
    change ((storage.1.read id.val).getD (shore,0)).1 = shore
    rw [found,Option.getD_some]
  have pathsRead : ∀ p ∈ ports, paths.read p.fringe.1 = p.strips := by
    intro p used
    obtain ⟨id,_,rfl⟩ := List.mem_map.mp used
    rfl
  let p : SavedHostSlotPlacement storage root (corner site,none) :=
    .copiedRoot site shore ports order shores outer
  have localBounds : ArchivedHostLiteralStripsBelow limit p.localInstructions :=
    copiedRootLocalInstructions_stripsBelow root site shore ports outer order shores limit
      (fun port seen i used => inside port.fringe.1 i ((pathsRead port seen).symm ▸ used)) outside
  refine ⟨p,copiedRootLayoutProgram_reads storage root site ports outer order paths pathsRead,?_⟩
  intro i hints atPort
  obtain ⟨token,inTree,equal⟩ := List.mem_map.mp atPort
  have thisToken : token = (.inr (.inl (i,hints)) : ArchivedHostToken) := Sum.inl.inj equal
  subst token
  rw [← p.openWithOwners_postorder owners] at inTree
  obtain ⟨instruction,used,printed⟩ := List.mem_flatMap.mp inTree
  rcases instruction with tok | number
  · have thisToken : (.inr (.inl (i,hints)) : ArchivedHostToken) = tok := List.mem_singleton.mp printed
    exact localBounds i hints (thisToken.symm ▸ used)
  · have refs : archivedHostRowReferences p.localInstructions = [] := p.localInstructions_references rfl
    have named : number ∈ archivedHostRowReferences p.localInstructions :=
      List.mem_filterMap.mpr ⟨.inr number,used,rfl⟩
    exact (List.not_mem_nil (refs ▸ named)).elim

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_reachedTerminalPaths := FieldedNonzeroConnectedInput D.residuePalette
abbrev ReachedTerminalPaths.trace (x : Input_reachedTerminalPaths D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
open ReachedTerminalPaths
abbrev ReachedTerminalPaths.graph (x : Input_reachedTerminalPaths D) := x.val.val.val.val.graph
abbrev ReachedTerminalPaths.source (x : Input_reachedTerminalPaths D) := publicBlockFaceMap (graph D x)
local notation "State" => CheckerboardReplayState G k

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  terminalProjectedRootTapeProgram checkerboardReplayClosedFoldReadProgram terminalProjectedLiveGroupingProgram
  terminalProjectedGroupingProgram projectedHostSubstituteRootsProgram

set_option maxRecDepth 2700 in
/-- The selected last host and its two actual numbered COPY
contours certify every path consumed by the terminal writer. -/
theorem checkerboardReplayClosedFoldReadProgram_pathsAtLast (x : Input_reachedTerminalPaths D)
    (clock : ℕ) (active : clock < (trace D x).length)
    (C : FieldedCheckerboardCutRead (source D x) x.val.property.1.1 ((trace D x).get ⟨clock,active⟩))
    (last : clock+1 = (trace D x).length) (old : State)
    (bank : LiveRootBankRead C old.roots old.boundHosts.1.1)
    (trees : ℕ → ProjectedHostTree)
    (archive : ProjectedHostArchiveRead (old.projectedArchive ++ old.liveProjected) trees)
    (linear : (AddressedPostorder.references (old.projectedArchive ++ old.liveProjected)).Nodup)
    (bases : Fin old.liveProjected.length → Fin C.current.dartCount)
    (faces : ProjectedLiveFaceRoster C old.liveProjected.length
      (fun i => trees (old.projectedArchive.length+i)) bases)
    (owned : ∀ i : Fin old.liveProjected.length, ∀ f ∈
      (trees (old.projectedArchive.length+i.val)).originalFringes, old.boundHosts.1.1.read f.1 = some f.2)
    (hostStrips : ∀ i : Fin old.liveProjected.length,
      (trees (old.projectedArchive.length+i.val)).StripsBelow old.registry.length)
    (inner : old.paths.1.StripsBelow old.registry.length) (outer : old.outer.StripsBelow old.registry.length)
    (owners : ℕ → SavedHostTree) :
    let out := checkerboardReplayClosedFoldReadProgram.run (old,(trace D x).get ⟨clock,active⟩)
    ∃ host : SavedHostTree, out.2.2.2.2 = host.postorder ∧
      ∀ leaf ∈ host.fringePaths,
        leaf.1.1 < old.boundHosts.1.1.1.length ∧ ∀ strip ∈ leaf.2, strip < old.registry.length := by
  intro output
  let step := (trace D x).get ⟨clock,active⟩
  let input := (old.terminalInput step).2.1
  let labels := foldedWhiteStepSlotsProgram.run step
  let mark := originalProjectedHostMark labels.1
  have black := fieldedEvenCheckerboardTraceProgram_blackRoot D.residuePalette x.val.val x.val.property.1 clock active C
  obtain ⟨face,there⟩ := faces.covers C.root black
  have uniquely : Function.Injective (Fin.val ∘ C.origin) := Fin.val_injective.comp C.forest.contours.injective
  obtain ⟨tip,_,atLabels,_,_⟩ := fieldedEvenCheckerboardTraceProgram_terminalHostSlots_withShore D.residuePalette
    x.val.val x.val.property.1 clock active C last
  change labels = ((C.origin C.root).val,(C.origin tip).val,(C.origin C.root).val,true) at atLabels
  have atBase : labels.1 = (C.origin C.root).val := congrArg Prod.fst atLabels
  have visible : ∃ i : Fin old.liveProjected.length, mark ∈
      (projectedHostCornerOccurrences (trees (old.projectedArchive.length+i.val))).map Prod.fst := by
    refine ⟨face,?_⟩
    change originalProjectedHostMark labels.1 ∈ _
    rw [atBase]
    exact ((faces.reads face).mark_mem_iff uniquely).mpr there
  obtain ⟨i,selected,emitted⟩ :=
    checkerboardReplayClosedFoldReadProgram_selected old step trees archive linear visible
  let host := trees (old.projectedArchive.length+i.val)
  have hit : originalProjectedHostMark (C.origin C.root).val ∈ (projectedHostCornerOccurrences host).map Prod.fst := by
    rw [← atBase]
    exact selected
  obtain ⟨distinct,opposite,order⟩ := fieldedEvenCheckerboardTraceProgram_terminalProjectedMarks D.residuePalette
    x.val.val x.val.property.1 clock active C last (bases i) host (faces.reads i) hit
  change labels.1 ≠ labels.2.1 at distinct
  change openedLeafShore labels.2.1 = !openedLeafShore labels.1 at opposite
  have baseShore : openedLeafShore labels.1 = shoreSide (publicBlockFaceHost (graph D x) (C.origin C.root)) := by
    rw [atBase]
    exact openedLeafShore_at_publicDart _ _
  have tipShore : openedLeafShore labels.2.1 = !shoreSide (publicBlockFaceHost (graph D x) (C.origin C.root)) :=
    opposite.trans (congrArg Bool.not baseShore)
  obtain ⟨baseRead,tipRead⟩ := framedCheckerboardTerminalCopyReads_live D x clock active C last
    old.negativeOffset old.roots old.boundHosts bank.contours bank.aligned.symm bank.shore
  rw [← baseShore] at baseRead
  rw [← tipShore] at tipRead
  let components := terminalWhiteRawComponents input.1
  let base := checkerboardBlackSocketPair old.negativeOffset labels.1
  let endAt := checkerboardBlackSocketPair old.negativeOffset labels.2.1
  obtain ⟨p,atP,belowP⟩ := exists_copiedRootLayoutProgram_boundedPlacement old.boundHosts.1 components.1.1
    base (openedLeafShore labels.1) old.paths.1 (old.outer.read labels.1) old.registry.length baseRead
    inner (outer labels.1) owners
  obtain ⟨q,atQ,belowQ⟩ := exists_copiedRootLayoutProgram_boundedPlacement old.boundHosts.1 components.1.2
    endAt (openedLeafShore labels.2.1) old.paths.1 (old.outer.read labels.2.1) old.registry.length tipRead
    inner (outer labels.2.1) owners
  obtain ⟨foundBase,foundTip,_⟩ := terminalCopiedRootLayoutsProgram_lookups input.1 input.2.1 input.2.2.1
    input.2.2.2 distinct
  let baseMark := originalProjectedHostMark labels.1
  let tipMark := originalProjectedHostMark labels.2.1
  have placedP : terminalProjectedRootTapeProgram.run (input,baseMark) = (p.openWithOwners owners).postorder :=
    terminalProjectedRootTapeProgram_placed input baseMark components.1.1 owners p
      (foundBase.trans (congrArg some atP))
  have placedQ : terminalProjectedRootTapeProgram.run (input,tipMark) = (q.openWithOwners owners).postorder :=
    terminalProjectedRootTapeProgram_placed input tipMark components.1.2 owners q
      (foundTip.trans (congrArg some atQ))
  let roots (key :
      LiveHostProjectorMark) := if key.2 = labels.1 then p.openWithOwners owners else q.openWithOwners owners
  have copied (key : LiveHostProjectorMark) (seen : key ∈ (projectedHostCornerOccurrences host).map Prod.fst) :
      terminalProjectedRootTapeProgram.run (input,key) = (roots key).postorder ∧
      ArchivedHostLiteralStripsBelow old.registry.length ((roots key).postorder.map Sum.inl) ∧
      ∀ f ∈ (roots key).fringePaths.map Prod.fst, old.boundHosts.1.1.read f.1 = some f.2 := by
    change ((projectedHostCornerOccurrences host).map Prod.fst).Perm [baseMark,tipMark] at order
    have certain := order.mem_iff.mp seen
    rw [List.mem_cons,List.mem_singleton] at certain
    rcases certain with rfl | rfl
    · simpa only [roots,baseMark,originalProjectedHostMark,ite_true] using
        And.intro placedP (And.intro belowP (p.copiedRootFringeEntries_read owners))
    · simpa only [roots,tipMark,originalProjectedHostMark,ite_eq_right distinct.symm] using
        And.intro placedQ (And.intro belowQ (q.copiedRootFringeEntries_read owners))
  let filled := host.substituteRoots roots
  have postorder := projectedHostSubstituteRootsProgram_postorder _ _ input host roots
    (fun key seen => (copied key seen).1)
  have outTape : output.2.2.2.2 = filled.postorder := by
    change (checkerboardReplayClosedFoldReadProgram.run (old,step)).2.2.2.2 = _
    rw [emitted]
    exact postorder
  refine ⟨filled,outTape,?_⟩
  intro leaf used
  have binding := host.substituteRoots_fringeEntries_read roots old.boundHosts.1.1 (owned i)
    (fun key seen => (copied key seen).2.2) leaf used
  have assigned := RootFringeDirectory.word_at_binding binding
  have strips := host.substituteRoots_stripsBelow roots old.registry.length (hostStrips i)
    (fun key seen => (copied key seen).2.1)
  refine ⟨(List.getElem?_eq_some_iff.mp assigned).choose,?_⟩
  intro strip seen
  obtain ⟨flags,located⟩ := (filled.fringePaths_origin leaf used).2.1 strip seen
  exact strips strip flags (List.mem_map_of_mem located)

end SymPlGH.Record
