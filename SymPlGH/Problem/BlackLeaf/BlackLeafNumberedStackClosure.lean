module

public import SymPlGH.Problem.BlackLeaf.BlackLeafTipFinisher
public import SymPlGH.Problem.BlackLeaf.BlackLeafProjectedCut

/-!
# Close the original black-leaf word at its numbered cut

The first stack bends the retiring tip's old word. Its own shore
selects the host word. The normalized host supplies the same
pre-sort left-arc addresses when closing a right tip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source.MapCode Matrix SymPlGH.Record.SavedHostTree
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext
open scoped BigOperators Matrix

variable {l r n m : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {arcWords : WordDag ℕ m} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (arcDirectory : ℕ → NativeArchivedHostStrip arcWords letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))

local notation "tape" => NativeSourceOneSegment.tape L V letter
local notation "mark" step => Prod.fst (blackBigonProjectedMarksProgram.run step)
local notation "control" step => nativeFringeControl L V (Prod.fst (mark step))
local notation "On" side => NativeHostFringeAt (sources := sources) (one := one) (nativeFringeControl L V side)
local notation "Visit" => RightTipSweepVisit (sources := sources) (one := one) L

end SymPlGH.Record
