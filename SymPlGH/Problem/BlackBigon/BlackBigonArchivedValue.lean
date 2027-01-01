module

public import SymPlGH.Problem.BlackBigon.BlackBigonLeftBasedHost
public import SymPlGH.Problem.Native.NativeHostArcCoordinates
public import SymPlGH.Problem.Native.NativeHostCornerSweepTape
public import SymPlGH.Problem.Native.NativeSortedHostValue

/-!
# Compare the original two-arc trace to its paid grouped read

The original predecessor strips supply the old internal
coordinates. The right-corner walk fixes its intermediate
colours. The same ordered exterior inputs feed the genuine
cup seams of the actual adjacent replay.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.MarkedOwnerCut
open Matrix SymPlGH.Record.SavedHostTree
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "H" => PlacedCheckerboardSource.matrix (sources one)
local notation "Fringes" => Roster sources one L V

end SymPlGH.Record
