module

public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredFanRoot
public import SymPlGH.Problem.BlackBigon.BlackBigonFanNames
public import SymPlGH.Problem.BlackBigon.BlackBigonFanPrefixBudget

/-!
# The measured tag-one allowance covers the two real contours

The command tape labels each visit with its original root. Both
fans preserve the entering physical names, so the same computed
allowance pays every prefix and its retained path versions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

attribute [local irreducible] blackBigonStackRootEndOrdersProgram blackBigonStackFanCommandsProgram
  blackBigonOneStripFanProgram blackBigonFanBudgetProgram blackBigonProjectedMarksProgram
  blackBigonStackFanOuterStepProgram blackBigonStackFanFoldRootProgram blackBigonMeasuredStackFanRootProgram

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {grouped : WordDag ℕ n} {ports : ℕ → PortRow R} {cuts : ℕ}

end SymPlGH.Record
