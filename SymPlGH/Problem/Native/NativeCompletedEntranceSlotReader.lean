module

public import SymPlGH.Problem.NativeSource.NativeSourceOneMenuProgram
public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardLocalReads

/-!
# Print both input banks of the actual completed entrance coupon

The completed owner keeps its own marked graph and contour.
The two port columns read its original right and left input
intervals, followed separately by the output interval.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.NativeBankShoreData
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {state : EntranceState source one} (J : EntranceCompletion DL DR state)

/-- Retain the literal graph and ordered contour, and print
the three separate port intervals in their map order. -/
abbrev CompletedEntranceCoupon (P : Presentation l r) :=
  LocalCoupon P × ((List TemplateSocket × List TemplateSocket) × List TemplateSocket)

private abbrev sockets := listBitEncoding templateSocketBits

/-- Each bank address comes from its input port in the same
paid marked graph. The contour reverses the input interval. -/
def EntranceCompletion.completedLocalCoupon : CompletedEntranceCoupon P :=
  let marked := J.owner.placed.gadget
  let right := List.ofFn fun i : Fin 2 =>
    localSocketNumber (marked.ports (Fin.castAdd state.arity (Fin.castAdd 2 i).rev))
  let left := List.ofFn fun i : Fin 2 =>
    localSocketNumber (marked.ports (Fin.castAdd state.arity (Fin.natAdd 2 i).rev))
  let result := List.ofFn fun i : Fin state.arity => localSocketNumber (marked.ports (Fin.natAdd 4 i))
  (readCoupon marked,((right,left),result))

variable {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {width count : ℕ} (slots : Slot ≃ Fin width)
  (coupons : Fin count → FixedCoupon original kind)

end SymPlGH.TwoSorted.NativeSourceOneRoster
