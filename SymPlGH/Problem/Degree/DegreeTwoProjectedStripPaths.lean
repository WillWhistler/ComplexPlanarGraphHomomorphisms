module

public import SymPlGH.Problem.Degree.DegreeTwoProjectedInverseMove

/-!
# Compare degree-two controls in two separately carried operands

Each control can lie in a different stack of paid strips.
Their two exposed seams are independent. Only the intermediate
corner colour is shared between the two parts of the inverse
sweep.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.NativeOwner
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.NativeHostStripPath
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

namespace SavedHostTree

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  [Nonempty I] {S : Type} {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "H" => PlacedCheckerboardSource.matrix (sources one)
local notation "Curried" => curriedValue L V directory fringe
local notation "Sweep" => sweptCornerValue L V directory fringe

end SavedHostTree

end SymPlGH.Record
