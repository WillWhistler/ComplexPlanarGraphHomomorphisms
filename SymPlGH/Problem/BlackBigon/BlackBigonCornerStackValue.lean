module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackRegistry
public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripValue
public import SymPlGH.Problem.Degree.DegreeTwoProjectedStripPaths

/-!
# Expand a carried black flag at all its actual occupied cuts

The inner frame supplies the colour to the next outer frame.
At every split the two arc blocks use the exact internal
coordinates at that same source, before taking any trace.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open Matrix SymPlGH.NativeOwner SymPlGH.CopyPartition
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open scoped BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {letters : ℕ → PortRow R}

local notation "H" => PlacedCheckerboardSource.matrix (sources one)

namespace NativeArchivedHostStrip

variable (strip : NativeArchivedHostStrip words letters sources one)

end NativeArchivedHostStrip

namespace ProjectedHostCornerContext

variable (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : ArchivedHostFringe → I → ℂ) (colour : LiveHostProjectorMark → I)

end ProjectedHostCornerContext

end SymPlGH.Record
