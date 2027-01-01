module

public import SymPlGH.Problem.Entrance.EntranceVacuumPayments
public import SymPlGH.Problem.Marked.MarkedTypedCutRead

/-!
# Contract the four named vacuum rails of a completed comparison

Both bank sources are the original paid columns. Their two-packet
seams are contracted over their own shores in the original input order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)

private abbrev Colour := Fin l ⊕ Fin r

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion
