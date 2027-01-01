module

public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredFanRoot
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOnGroupedPlacement

/-!
# Place both measured black fans on the same grouped word

The first stack's occupied aliases remain in the second stack's
registry. Both command lists therefore use the actual shared word
extension, with their original source and two seam endpoints.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}

private abbrev Clock := FieldedCheckerboardStep × (RootRoster × ℕ)

attribute [local irreducible] blackBigonStackRootEndOrdersProgram blackBigonStackFanCommandsProgram
  blackBigonOneStripFanProgram blackBigonProjectedMarksProgram

end SymPlGH.Record
