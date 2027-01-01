module

public import SymPlGH.Problem.Degree.DegreeTwoSavedCornerPaths

/-!
# Read the exact placed corner packets of the saved middle

The live strips use consecutive positions on the flow already
used for the saved decoder strips. The forward packet is placed
before the previous corner path, at its COPY root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.NativeOwner SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)
  (letter : ℕ → NativeSourceOneSegment sources one)

attribute [local irreducible] degreeTwoSavedCornerReplayProgram degreeTwoSavedCornerFanProgram
  degreeTwoDecoratedVisitsProgram NativeSourceOneSegment.tape

end SymPlGH.Record
