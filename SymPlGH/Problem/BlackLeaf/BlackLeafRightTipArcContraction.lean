module

public import SymPlGH.Problem.BlackLeaf.BlackLeafRightTipSweepColumn
public import SymPlGH.Problem.BlackBigon.BlackBigonArchivedValue

/-!
# Read the swept right-tip coefficient at the original arc seams

The same internal ports occur in the opened arc and in the transported
right tip. At each left leaf, its chosen input and the new input are
the two occupied ends of its original inverse crossing.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.SavedHostTree

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry
open SymPlGH.Record.NativeHostStripPath Matrix
open scoped BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {n : ℕ} {words : WordDag ℕ n} {letters : ℕ → PortRow R}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (directory : ℕ → NativeArchivedHostStrip words letters sources one)
  (fringe : (f : ArchivedHostFringe) → NativeHostFringeAt (sources := sources) (one := one)
    (nativeFringeControl L V f.2.1))
  (bindings : List ℕ)

variable {E : Type} [AddCommMonoid E] [Module ℂ E]

local notation "Right" => NativeHostFringeAt (sources := sources) (one := one) V
local notation "Visit" => RightTipSweepVisit (sources := sources) (one := one) L

end SymPlGH.Record.SavedHostTree
