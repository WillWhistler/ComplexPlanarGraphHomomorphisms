module

public import SymPlGH.Problem.Terminal.TerminalProjectedLeafReads
public import SymPlGH.Problem.NativeSource.NativeSourceOneArchiveCut
public import SymPlGH.Problem.Native.NativeFringePacketReplay

/-!
# The native packets of the printed terminal fringe paths
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeSourceOneSegment SymPlGH.TwoSorted.NativeFringeEntry

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ} {I S : Type} [Fintype I] [DecidableEq I]
  {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (words : WordDag ℕ n) (letter : ℕ → NativeSourceOneSegment sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "Tape" => NativeSourceOneSegment.tape L V letter words

attribute [local irreducible] NativeSourceOneSegment.tape
  terminalProjectedRootTapeProgram projectedHostSubstituteRootsProgram

namespace RootFringeDirectory

end RootFringeDirectory

end SymPlGH.Record
