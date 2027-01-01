module

public import SymPlGH.Problem.RootShoreMoves
public import SymPlGH.Problem.Numbered.NumberedDegreeTwoDecoderFan

/-!
# Read the shores of the original COPY decoder fan

The initial tags and every allocated tag have the public shore
at their numbered contact. The actual chronological root roster
preserves this read. A paid word binding uses the same numeral.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_numberedRootShoreReads := FieldedNonzeroConnectedInput D.residuePalette
private abbrev graph (x : Input_numberedRootShoreReads D) := x.val.val.val.val.graph
private abbrev source (x : Input_numberedRootShoreReads D) := publicBlockFaceMap (graph D x)
abbrev NumberedRootShoreReads.trace (x : Input_numberedRootShoreReads D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
open NumberedRootShoreReads

abbrev NumberedRootShoreReads.initial (x : Input_numberedRootShoreReads D) : NumberedRootRoster × List Bool :=
  ((framedInitialNumberedRootRosterProgram D).run x,((framedInitialFringeDirectoryProgram D).run x).2)

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedCheckerboardNumberedRootMoveProgram

/-- Follow the same original trace as the numbered root replay.
The attached table contains one shore bit per allocated decoder. -/
def framedCheckerboardNumberedRootShorePrefix (x : Input_numberedRootShoreReads D) (clock : ℕ) :
    NumberedRootRoster × List Bool :=
  stateAfter fieldedCheckerboardNumberedRootShoreMoveProgram.run (initial D x) ((trace D x).take clock)

private theorem copiedRootDecoderName_mem (root : List DecoratedRootSlot) (site : CheckerboardSocketPair)
    {id : ℕ} (listed : id ∈ copiedRootDecoderNames root site) : (true,id) ∈ root := by
  unfold copiedRootDecoderNames at listed
  obtain ⟨⟨tag,n⟩,visited,rfl⟩ := List.mem_map.mp listed
  obtain ⟨present,isFringe⟩ := List.mem_filter.mp visited
  change tag = true at isFringe
  subst tag
  rw [degreeTwoPhysicalVisitsProgram_run] at present
  split at present
  · exact (List.mem_append.mp present).elim List.mem_of_mem_drop List.mem_of_mem_take
  · exact (List.not_mem_nil present).elim

private theorem RootFringeDirectory.word_of_shore (directory : RootFringeDirectory) (id : ℕ) (side : Bool)
    (aligned : directory.1.length = directory.2.length) (tag : directory.2[id]? = some side) :
    ∃ word, directory.read id = some (side,word) := by
  have inside := (List.getElem?_eq_some_iff.mp tag).1
  have handle : id < directory.1.length := aligned.symm ▸ inside
  refine ⟨directory.1[id],?_⟩
  simp only [RootFringeDirectory.read,tag,List.getElem?_eq_getElem handle,Option.bind_some,Option.map_some]

/-- The paid directory reads each decoder on the shore of its
original live corner. -/
theorem RootRosterReadsShore.decoder_at_corner {directory : RootFringeDirectory} {roots : RootRoster}
    (read : RootRosterReadsShore directory.2 roots) (aligned : directory.1.length = directory.2.length)
    {row : List DecoratedRootSlot} (inRoots : row ∈ roots) {name id : ℕ}
    (atCorner : (false,name) ∈ row) (atDecoder : (true,id) ∈ row) :
    ∃ word, directory.read id = some (openedLeafShore name,word) := by
  obtain ⟨side,same⟩ := read row inRoots
  have shore : openedLeafShore name = side := same (false,name) atCorner
  rw [shore]
  exact directory.word_of_shore id side aligned (same (true,id) atDecoder)

/-- The root roster reads the shores of a copied word. -/
theorem RootRosterReadsShore.copyWord {directory : RootFringeDirectory} {roots : RootRoster}
    (read : RootRosterReadsShore directory.2 roots) (aligned : directory.1.length = directory.2.length)
    {row : List DecoratedRootSlot} (inRoots : row ∈ roots) (site : CheckerboardSocketPair)
    (atCorner : (false,site.1) ∈ row) {id : ℕ} (inCopy : id ∈ copiedRootDecoderNames row site) :
    ∃ word, directory.read id = some (openedLeafShore site.1,word) :=
  read.decoder_at_corner aligned inRoots atCorner (copiedRootDecoderName_mem row site inCopy)

end SymPlGH.Record
