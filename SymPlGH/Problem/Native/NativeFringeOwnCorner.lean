module

public import SymPlGH.Problem.SavedHostCornerLaw

/-!
# Keep the original decoder's own corner law through a measured bend

The bend uses the two displayed positions in the same marked strip.
The own corner law follows the exact native packet when the old
decoder is re-expressed at those positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.NativeHostFringeAt

open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {side : Bool} {host : CheckerboardEncoderControl R side (if side then rc else lc) embed}
  {n : ℕ} {d : WordDag ℕ n} {ports : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "H" => PlacedCheckerboardSource.matrix (sources one)

private def column (F : NativeHostFringeAt (sources := sources) (one := one) host)
    (x : F.entry.Index) : Matrix I I ℂ := {F with input := x}.hostFactor

end SymPlGH.Record.NativeHostFringeAt

namespace SymPlGH.Record.SavedHostTree

open SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {d : WordDag ℕ n} {ports : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip d ports sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

end SymPlGH.Record.SavedHostTree
