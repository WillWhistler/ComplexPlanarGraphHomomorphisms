module

public import SymPlGH.Problem.Native.NativeFringeReplayValue
public import SymPlGH.Problem.Native.NativeGroupedFringeRows
public import SymPlGH.Problem.Native.NativeCurriedHostProduct
public import SymPlGH.Problem.BlackLeaf.BlackLeafPetalValue
/-!
# Read the two actual grouped decoders at adjacent black corners

The sorted roster splits into its right and left paid rows.
Its ordered old input splits at the same boundary and reads the
literal decoder of each grouped row at the retained colour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedOwnerCut
open scoped Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Left" => NativeFringeEntry sources one L
local notation "Right" => NativeFringeEntry sources one V
local notation "Placed" => NamedHostFringe Left Right
local notation "Fringes" => Roster sources one L V
local notation "H" => PlacedCheckerboardSource.matrix (sources one)

variable (side : Bool)

local notation "Control[" s "]" => SymPlGH.Record.nativeFringeControl L V s

end SymPlGH.TwoSorted.NativeFringeEntry
