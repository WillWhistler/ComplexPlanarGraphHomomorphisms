module

public import SymPlGH.Problem.ArchivedHostLeafPaths
public import SymPlGH.Problem.Native.NativeCurriedHostProduct
public import SymPlGH.Problem.Native.NativeBlackFringeReplayTape
public import SymPlGH.Core.Native.NativeFringeReplayProgram

/-!
# Replay the placed fringe roster of an opened host product

Each pure entry takes its actual source-one packet from the
original decoder and the enclosing strips. Its name and shore
come from that original occurrence. The printed stable sort
can use this same roster at any old boundary coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.MarkedOwnerCut

/-- The original shore and occurrence number are also the
site read by the paid fringe sort. -/
def archivedHostLeafPathKey (row : ArchivedHostLeafPath) : Bool × ℕ := (row.1.2.1,row.1.1)

abbrev N_nativeCurriedHostRoster := natBitEncoding
abbrev B_nativeCurriedHostRoster := boolBitEncoding
abbrev NativeCurriedHostRoster.Tokens := listBitEncoding (layeredHostInstructionBits archivedHostFringeBits)
open NativeCurriedHostRoster

def archivedHostPathKeyProgram : Program ArchivedHostLeafPath (Bool × ℕ) archivedHostLeafPathBits fringeSiteBits := by
  let fields := projectFirst archivedHostFringeBits (listBitEncoding N_nativeCurriedHostRoster)
  let mark := (projectSecond N_nativeCurriedHostRoster (prodBitEncoding B_nativeCurriedHostRoster N_nativeCurriedHostRoster)).comp fields
  exact ((projectFirst B_nativeCurriedHostRoster N_nativeCurriedHostRoster).comp mark).fanout ((projectFirst N_nativeCurriedHostRoster (prodBitEncoding B_nativeCurriedHostRoster N_nativeCurriedHostRoster)).comp fields)

/-- Read the two arcs from their own postorder tapes. The
sort visits their pure entries in the same linear order. -/
def sortOpenedHostFringesProgram : Program
    (List (FixedRecordInstruction Unit (Option ArchivedHostFringe) ℕ Unit) ×
      List (FixedRecordInstruction Unit (Option ArchivedHostFringe) ℕ Unit))
    FringeSortState (prodBitEncoding Tokens Tokens) fringeSortStateBits :=
  let first := archivedHostFringePathsProgram.comp (projectFirst Tokens Tokens)
  let last := archivedHostFringePathsProgram.comp (projectSecond Tokens Tokens)
  let both := (appendFramedList archivedHostLeafPathBits).comp (first.fanout last)
  sortFringesProgram.comp ((mapFramedList archivedHostPathKeyProgram).comp both)

/-- The sort program on the postorders of two saved host trees returns the sorted keys of their
    combined fringe paths. -/
theorem sortOpenedHostFringesProgram_exact (first last : SavedHostTree) :
    sortOpenedHostFringesProgram.run (first.postorder,last.postorder) =
      sortFringes ((first.fringePaths ++ last.fringePaths).map archivedHostLeafPathKey) := by
  simp only [sortOpenedHostFringesProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    archivedHostFringePathsProgram_exact,appendFramedList_run,mapFramedList_run,sortFringesProgram_run]
  rfl

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

variable
  (atPins : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

end SymPlGH.Record
