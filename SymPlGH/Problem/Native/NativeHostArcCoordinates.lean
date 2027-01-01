module

public import SymPlGH.Problem.Native.NativeCurriedHostRoster
public import SymPlGH.Problem.Native.NativeFringeReplayValue

/-!
# Keep the original decoder coordinates in the printed arc roster

The enclosing strip path changes the column of a decoder at
its occupied carrier. The placed decoder and its original
occurrence name agree with the row read by the paid writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.SavedHostTree

open SymPlGH.NativeOwner SymPlGH.TwoSorted
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.TwoSorted.MarkedOwnerCut

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "Fringes" => Roster sources one L V

end SymPlGH.Record.SavedHostTree
