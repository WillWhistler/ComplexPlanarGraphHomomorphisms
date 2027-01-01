module

public import SymPlGH.Problem.ArchivedHostLeafWordTape
public import SymPlGH.Problem.Native.NativeCurriedHostRoster
public import SymPlGH.Problem.Native.NativeFringeReplayBindings
public import SymPlGH.Problem.Native.NativeSortedFringeWordGroups

/-!
# Group the original leaves of an archived black bigon

The opened arcs supply the pure leaf paths. First the paid word
replay puts each saved strip on the literal ordered cut. Then
the stable fringe replay and COPY group writer use those same
rebound occurrences and the original empty word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.MarkedOwnerCut

abbrev N_blackBigonArchivedGroupWords := natBitEncoding
abbrev Roots_blackBigonArchivedGroupWords := listBitEncoding N_blackBigonArchivedGroupWords
abbrev BlackBigonArchivedGroupWords.Dir := prodBitEncoding Roots_blackBigonArchivedGroupWords Roots_blackBigonArchivedGroupWords
open BlackBigonArchivedGroupWords
abbrev BlackBigonArchivedGroupWords.Token := FixedRecordInstruction Unit (Option ArchivedHostFringe) ℕ Unit
abbrev BlackBigonArchivedGroupWords.Tokens := listBitEncoding (layeredHostInstructionBits archivedHostFringeBits)
abbrev BlackBigonArchivedGroupWords.Arcs := prodBitEncoding Tokens Tokens
abbrev State_blackBigonArchivedGroupWords := prodBitEncoding groupedWordStateBits Dir
/-- The bit encoding of pairs of `State` and `Arcs`. -/
abbrev archivedHostGroupedInputBits := prodBitEncoding State_blackBigonArchivedGroupWords Arcs

/-- The grouped receipt of an archived black bigon. -/
abbrev ArchivedHostGroupedReceipt := ((AddressedWord × (ℕ × ℕ)) × List ℕ) × List ℕ

/-- The bit encoding of `ArchivedHostGroupedReceipt`, as pairs of `sortedFringeGroupedStateBits`
    and `Roots`. -/
abbrev archivedHostGroupedReceiptBits : BitEncoding ArchivedHostGroupedReceipt :=
  prodBitEncoding sortedFringeGroupedStateBits Roots_blackBigonArchivedGroupWords

/-- Keep the swap trail and the two printed member lists that
actually feed the paid group writer. -/
def archivedHostGroupedWithSortProgram :
    Program ((GroupedWordState × (List ℕ × List ℕ)) × (List Token × List Token))
      (ArchivedHostGroupedReceipt × FringeSortState) archivedHostGroupedInputBits
      (prodBitEncoding archivedHostGroupedReceiptBits fringeSortStateBits) := by
  let state := projectFirst State_blackBigonArchivedGroupWords Arcs
  let arcs := projectSecond State_blackBigonArchivedGroupWords Arcs
  let based := (projectFirst groupedWordStateBits Dir).comp state
  let dirs := (projectSecond groupedWordStateBits Dir).comp state
  let words := (projectFirst addressedWordBits N_blackBigonArchivedGroupWords).comp based
  let empty := (projectSecond addressedWordBits N_blackBigonArchivedGroupWords).comp based
  let old := (projectFirst Roots_blackBigonArchivedGroupWords Roots_blackBigonArchivedGroupWords).comp dirs
  let strips := (projectSecond Roots_blackBigonArchivedGroupWords Roots_blackBigonArchivedGroupWords).comp dirs
  let first := archivedHostFringePathsProgram.comp ((projectFirst Tokens Tokens).comp arcs)
  let last := archivedHostFringePathsProgram.comp ((projectSecond Tokens Tokens).comp arcs)
  let rows := (appendFramedList archivedHostLeafPathBits).comp (first.fanout last)
  let placed := archivedHostLeafWordTapeProgram.comp ((words.fanout old).fanout (strips.fanout rows))
  let printed := sortOpenedHostFringesProgram.comp arcs
  let Plan := prodBitEncoding N_blackBigonArchivedGroupWords fringeSortStateBits
  let Stage := fringeWordTableBits
  let ready := placed.fanout (empty.fanout printed)
  let remapped := projectFirst Stage Plan
  let plan := projectSecond Stage Plan
  let newWords := (projectFirst addressedWordBits Roots_blackBigonArchivedGroupWords).comp remapped
  let newDirectory := (projectSecond addressedWordBits Roots_blackBigonArchivedGroupWords).comp remapped
  let grouped := sortedFringeGroupedStateProgram.comp
    ((newWords.fanout ((projectFirst N_blackBigonArchivedGroupWords fringeSortStateBits).comp plan)).fanout
      (newDirectory.fanout ((projectSecond N_blackBigonArchivedGroupWords fringeSortStateBits).comp plan)))
  exact ((grouped.fanout newDirectory).fanout ((projectSecond N_blackBigonArchivedGroupWords fringeSortStateBits).comp plan)).comp ready

/-- Write both groups and retain the first decoder bindings used
by the same paid sort. -/
def archivedHostGroupedWithPresortProgram :
    Program ((GroupedWordState × (List ℕ × List ℕ)) × (List Token × List Token))
      ArchivedHostGroupedReceipt archivedHostGroupedInputBits archivedHostGroupedReceiptBits :=
  (projectFirst archivedHostGroupedReceiptBits fringeSortStateBits).comp archivedHostGroupedWithSortProgram

/-- The first component of the grouped sort program's output is the output of the grouped presort
    program. -/
theorem archivedHostGroupedWithSortProgram_fst (input : (GroupedWordState × (List ℕ × List ℕ)) ×
    (List Token × List Token)) :
    (archivedHostGroupedWithSortProgram.run input).1 = archivedHostGroupedWithPresortProgram.run input := rfl

/-- The original grouped result is the first qualified read of
the shared sort. -/
def archivedHostGroupedProgram :
    Program ((GroupedWordState × (List ℕ × List ℕ)) × (List Token × List Token))
      ((AddressedWord × (ℕ × ℕ)) × List ℕ) archivedHostGroupedInputBits sortedFringeGroupedStateBits :=
  (projectFirst sortedFringeGroupedStateBits Roots_blackBigonArchivedGroupWords).comp archivedHostGroupedWithPresortProgram

/-- The first component of the grouped presort program is the grouped program. -/
theorem archivedHostGroupedWithPresortProgram_fst (input : (GroupedWordState × (List ℕ × List ℕ)) ×
    (List Token × List Token)) :
    (archivedHostGroupedWithPresortProgram.run input).1 = archivedHostGroupedProgram.run input := by
  simp only [archivedHostGroupedProgram,Program.comp_run,projectFirst_run]

/-- The grouped sort program replays the leaf words of the fringe paths of both arcs, groups them
    with the sorted opened fringes, and also returns the replayed root words and the sorted
    fringes. -/
theorem archivedHostGroupedWithSortProgram_run (state : GroupedWordState) (roots stripRoots : List ℕ)
    (arcs : List Token × List Token) :
    let rows := archivedHostFringePathsProgram.run arcs.1 ++ archivedHostFringePathsProgram.run arcs.2
    let before := archivedHostLeafWordTapeProgram.run ((state.1,roots),stripRoots,rows)
    let printed := sortOpenedHostFringesProgram.run arcs
    archivedHostGroupedWithSortProgram.run ((state,roots,stripRoots),arcs) =
      ((sortedFringeGroupedStateProgram.run ((before.1,state.2),before.2,printed),before.2),printed) := by
  simp only [archivedHostGroupedWithSortProgram,Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,appendFramedList_run]

/-- The grouped presort program. -/
theorem archivedHostGroupedWithPresortProgram_run (state : GroupedWordState) (roots stripRoots : List ℕ)
    (arcs : List Token × List Token) :
    let rows := archivedHostFringePathsProgram.run arcs.1 ++ archivedHostFringePathsProgram.run arcs.2
    let before := archivedHostLeafWordTapeProgram.run ((state.1,roots),stripRoots,rows)
    let printed := sortOpenedHostFringesProgram.run arcs
    archivedHostGroupedWithPresortProgram.run ((state,roots,stripRoots),arcs) =
      (sortedFringeGroupedStateProgram.run ((before.1,state.2),before.2,printed),before.2) := by
  rw [← archivedHostGroupedWithSortProgram_fst,archivedHostGroupedWithSortProgram_run]

/-- The grouped program groups the original leaves of an archived black bigon into words. -/
theorem archivedHostGroupedProgram_run (state : GroupedWordState) (roots stripRoots : List ℕ)
    (first last : SavedHostTree) :
    let rows := first.fringePaths ++ last.fringePaths
    let before := archivedHostLeafWordTapeProgram.run ((state.1,roots),stripRoots,rows)
    let printed := sortOpenedHostFringesProgram.run (first.postorder,last.postorder)
    archivedHostGroupedProgram.run ((state,roots,stripRoots),first.postorder,last.postorder) =
      sortedFringeGroupedStateProgram.run ((before.1,state.2),before.2,printed) := by
  rw [← archivedHostGroupedWithPresortProgram_fst,archivedHostGroupedWithPresortProgram_run]
  simp only [archivedHostFringePathsProgram_exact]

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

end SymPlGH.Record
