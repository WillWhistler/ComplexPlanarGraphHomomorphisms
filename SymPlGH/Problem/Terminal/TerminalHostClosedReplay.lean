module

public import SymPlGH.Problem.Native.NativeSortedHostValue
public import SymPlGH.Problem.Native.NativeHostArcCoordinates
public import SymPlGH.Problem.Native.NativeHostCornerSweepTape
/-!
# Close the sorted physical host by its two counits

The closed trace is read on the original inputs through the paid
interchanges. Both grouped counits retain their full coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.CopyPartition SymPlGH.NativeOwner
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.MarkedOwnerCut
open Matrix SymPlGH.Record.SavedHostTree
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Fringes" => Roster sources one L V
local notation "q" => (Fintype.card I : ℂ)

variable {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

end SymPlGH.Record
