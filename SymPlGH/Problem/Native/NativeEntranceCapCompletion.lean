module

public import SymPlGH.Problem.NativeSource.NativeSourceOneFixedCoupons
public import SymPlGH.Problem.NativePacket.NativePacketClosePairedStart

/-!
# Complete an actual paid cap on its original source-one word

Bending a cap reads the genuine dual of its original incoming
word. The empty output contributes no physical lane and the
literal cap table keeps every assigned input colour.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceState

open SymPlGH.TwoSorted.NativePacketCut SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {X : Type} [Fintype X] [DecidableEq X] {u : Fin n → Bool} {p : Fin n → R.PortCurrent}
  (A : NativeMarkedSourcePacket source one one u p X)
  {f : Matrix Unit X ℂ} (F : A.cut.PaidMap (NativePacketCut.empty R embed) f)

/-- The same paid cap as a filled state of the actual signed
dual packet at source one. -/
def ofPaidCap : EntranceState source one where
  arity := n
  word := u ∘ Fin.rev
  currents := fun i => -p i.rev
  Index := X
  packet := A.dual
  value i := f () i
  state := F.bend.removeEmptyOutputLeft

variable [Nonempty I] {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  (left : NativeBankShoreData L) (right : NativeBankShoreData Q)

end SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceState
