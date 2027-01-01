module

public import SymPlGH.Problem.Native.NativeFringeShoreUnit
public import SymPlGH.Problem.Native.NativeBlackFringeReplayTape
public import SymPlGH.Core.Native.NativeFringeReplayOrder

/-!
# Group the replayed old occurrences by their physical shore

The two ordered lists are the two printed subsequences. The
native product uses each whole signed word once, followed by
the same original one-site control.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedOwnerCut
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

/-- Compose the coordinate products in the displayed order,
without flattening any of the signed input words. -/
def groupList {side : Bool} (host : CheckerboardEncoderControl R side (if side then rc else lc) embed) :
    List (NativeFringeEntry sources one host) → NativeFringeEntry sources one host
  | [] => ofPlacement (NativeFringePlacement.unit (source := sources) (one := one) L V host)
  | first :: rest => ofPlacement (first.placement.group L V (groupList host rest).placement)

local notation "Roster" => NativeFringeEntry.Roster sources one L V

end SymPlGH.TwoSorted.NativeFringeEntry
