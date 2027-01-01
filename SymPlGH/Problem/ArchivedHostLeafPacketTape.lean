module

public import SymPlGH.Problem.ArchivedHostStripPackets
public import SymPlGH.Problem.ArchivedHostLeafWordTape
public import SymPlGH.Problem.Native.NativeCurriedHostRoster
public import SymPlGH.Problem.Native.NativeFringeReplayBindings
/-!
# Read complete source packets after archived leaf paths

Each old strip is read at its original word address. The lower
bindings keep both the paid decoder and the two shores across
all the recorded strip visits.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry MarkedOwnerCut

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Packet" => NativeSourceOneSegment sources one

end SymPlGH.Record
