module

public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipArcContraction

/-!
# Close the selected paid right group on the measured arc

The right tip joins the paid host column at their common colour
after it crosses the original first arc. The base reads the
same sorted group and the same original cup incidences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner Matrix SymPlGH.Record.SavedHostTree
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.MarkedOwnerCut
open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "Right" => NativeHostFringeAt (sources := sources) (one := one) V
local notation "Roster" => NativeFringeEntry.Roster sources one L V

end SymPlGH.Record
