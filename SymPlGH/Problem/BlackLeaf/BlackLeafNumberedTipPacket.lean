module

public import SymPlGH.Problem.BlackLeaf.BlackLeafNumberedTipWord
public import SymPlGH.Problem.Native.NativeFringePacketReplay
public import SymPlGH.Problem.Native.NativeSortedFringeWordGroups
/-!
# The actual original packet at the numbered retiring tip

The host group occupies the former black anchor. Each old contact
uses the packet at its current occurrence address, and the final
root carries the exact payment of the assembled original tip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source.MapCode
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

local notation "Right" => NativeFringeEntry sources one V

end SymPlGH.Record
