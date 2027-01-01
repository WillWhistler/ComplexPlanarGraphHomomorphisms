module

public import SymPlGH.Problem.Terminal.TerminalCopiedRootCensus
public import SymPlGH.Problem.Terminal.TerminalProjectedRootTapes
public import SymPlGH.Problem.Terminal.TerminalProjectedFringeCensus

/-!
# Keep the terminal decoder's original typed word binding

The two COPY contours read their decoder entries from the
current paid directory. The older host leaves retain their
original payloads. Both reads survive every enclosing strip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree

/-- If the directory reads `entry` at `id`, the fringe word list holds `entry.2` at position `id`. -/
theorem RootFringeDirectory.word_at_binding {directory : RootFringeDirectory} {id : ℕ} {entry : Bool × ℕ}
    (readEntry : directory.read id = some entry) : directory.1[id]? = some entry.2 := by
  rw [RootFringeDirectory.read] at readEntry
  obtain ⟨tag,present,mapped⟩ := Option.bind_eq_some_iff.mp readEntry
  obtain ⟨handle,atHandle,saved⟩ := Option.map_eq_some_iff.mp mapped
  exact atHandle.trans (congrArg (fun pair : Bool × ℕ => some pair.2) saved)

private theorem throughStrips_fringeEntries (tree : SavedHostTree) (strips : List ℕ) :
    (tree.throughStrips strips).fringePaths.map Prod.fst = tree.fringePaths.map Prod.fst := by
  induction strips generalizing tree with
  | nil => rfl
  | cons address tail ih =>
    change (throughStrips (.unary address [] tree) tail).fringePaths.map Prod.fst = _
    rw [ih]
    simp only [SavedHostTree.fringePaths,List.map_map,Function.comp_def]

private theorem copiedRootProduct_fringeEntries {storage : HostOccurrenceStorage}
    (ports : List (SavedRootCopyPort storage)) :
    (orderedProduct (ports.map rootLeg)).fringePaths.map Prod.fst = ports.map SavedRootCopyPort.fringe := by
  induction ports with
  | nil => rfl
  | cons port tail ih =>
    change (SavedHostTree.fringePaths (.binary () [] (rootLeg port) (orderedProduct (tail.map rootLeg)))).map Prod.fst =
        _
    rw [SavedHostTree.fringePaths,List.map_append,ih,rootLeg,throughStrips_fringeEntries]
    rfl

/-- A fringe from a placed COPY row has exactly the paid
directory entry transported by that original root leg. -/
theorem SavedHostSlotPlacement.copiedRootFringeEntries_read {storage : HostOccurrenceStorage}
    {root : List DecoratedRootSlot} {site : CheckerboardSocketPair}
    (placement : SavedHostSlotPlacement storage root (corner site,none)) (owner : ℕ → SavedHostTree)
    (entry : ArchivedHostFringe) (placed : entry ∈ (placement.openWithOwners owner).fringePaths.map Prod.fst) :
    storage.1.read entry.1 = some entry.2 := by
  cases placement with
  | copiedRoot site shore ports marked common outer =>
    change entry ∈ (throughStrips (orderedProduct (ports.map rootLeg)) outer).fringePaths.map Prod.fst at placed
    rw [throughStrips_fringeEntries,copiedRootProduct_fringeEntries] at placed
    obtain ⟨port,_,rfl⟩ := List.mem_map.mp placed
    exact port.read

/-- Substituting actual paid roots preserves the common binding
on every old fringe as well as every newly closed COPY leg. -/
theorem ProjectedHostTree.substituteRoots_fringeEntries_read (host : ProjectedHostTree)
    (roots : LiveHostProjectorMark → SavedHostTree) (directory : RootFringeDirectory)
    (old : ∀ f ∈ host.originalFringes, directory.read f.1 = some f.2)
    (copied : ∀ mark ∈ (projectedHostCornerOccurrences host).map Prod.fst,
      ∀ f ∈ (roots mark).fringePaths.map Prod.fst, directory.read f.1 = some f.2) :
    ∀ leaf ∈ (host.substituteRoots roots).fringePaths, directory.read leaf.1.1 = some leaf.1.2 := by
  intro leaf found
  have born := (host.substituteRoots_fringes roots).mem_iff.mp (List.mem_map_of_mem found)
  rcases List.mem_append.mp born with original | installed
  · exact old leaf.1 original
  · obtain ⟨mark,used,placed⟩ := List.mem_flatMap.mp installed
    exact copied mark used leaf.1 placed

end SymPlGH.Record
