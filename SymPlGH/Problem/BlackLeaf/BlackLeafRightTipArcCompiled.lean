module

public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipPaidGrouping
public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipSweptGroup

/-!
# Compile the occupied visit list from the right-arc contraction

The contraction determines the pins. The printed sweep selects
their original handles, and its emitted word receives exactly
the transported decoder before closure at the shared host group.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner Matrix SymPlGH.Record.SavedHostTree
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)
  {m : ℕ} {old : WordDag ℕ m} {letters : ℕ → PortRow R}
  (directory : ℕ → NativeArchivedHostStrip old letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "Right" => NativeHostFringeAt (sources := sources) (one := one) V
local notation "Visit" => RightTipSweepVisit (sources := sources) (one := one) L
local notation "carry" => NativeHostFringeAt.rightTipAcrossFringe L V
local notation "tape" => NativeSourceOneSegment.tape L V letter

end SymPlGH.Record
