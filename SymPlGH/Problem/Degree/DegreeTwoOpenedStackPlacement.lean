module

public import SymPlGH.Problem.Placed.PlacedCopyFanFold
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOnGroupedPlacement

/-!
# Place both measured M2 endpoint stacks on their paid registry

The first opening writes the strip aliases used by the second
opening. The two endpoint folds start from the resulting typed
registry, with the same word at every old strip address.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n births cuts : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}

private abbrev removeMark (clock : CopyFanClock) :=
  originalProjectedHostMark (degreeTwoStepAnchorProgram.run clock.1)

attribute [local irreducible] degreeTwoOpenedFanCommandsProgram degreeTwoOpenedFanFoldProgram
  degreeTwoCopyFanSelector

end SymPlGH.Record
