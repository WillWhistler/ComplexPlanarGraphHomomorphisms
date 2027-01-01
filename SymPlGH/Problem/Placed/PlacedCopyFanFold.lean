module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFoldNative
public import SymPlGH.Problem.Degree.DegreeTwoOpenedFanFoldRead

/-!
# Read the typed addresses throughout a counted COPY fold

Each visit starts from the paid table returned by the preceding
visit. The entering source and alias addresses keep their packets,
and both path banks follow the numbered writes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  {words : WordDag ℕ n} {ports : ℕ → PortRow R}
  {initial : BlackBigonStackFanCarry} {original : ℕ → NativeArchivedHostStrip words ports sources one}
  {cuts : ℕ}

attribute [local irreducible] copyFanOuterStepProgram copyFanStepReadProgram physicalCopyFanClockReplayProgram
  degreeTwoOpenedFanFoldProgram degreeTwoOpenedFanCommandsProgram degreeTwoCopyFanSelector

namespace BlackBigonFanStateRead

end BlackBigonFanStateRead

end SymPlGH.Record
