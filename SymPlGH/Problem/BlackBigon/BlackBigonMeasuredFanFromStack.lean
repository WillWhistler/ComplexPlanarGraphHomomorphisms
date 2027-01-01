module

public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredFanVisits
public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredFanRead
public import SymPlGH.Core.Native.NativeWordAddressedExtension
public import SymPlGH.Problem.Degree.DegreeTwoFoldPathBounds

/-!
# Start the measured tag-one fan on the real grouped receipt

The original paid host produces the two occupied stacks. The
literal grouped word extends the original tape, and both placed
fans feed one numbered successor on that same extension.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

variable {l r n m births cuts : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {grouped : WordDag ℕ m} {ports : ℕ → PortRow R}

attribute [local irreducible] blackBigonStackReplayProgram blackBigonProjectedMarksProgram
  blackBigonOneStripFanProgram blackBigonStackRootEndOrdersProgram blackBigonStackFanCommandsProgram
  blackBigonStackFanOuterStepProgram blackBigonMeasuredStackFanRootProgram

end SymPlGH.Record
