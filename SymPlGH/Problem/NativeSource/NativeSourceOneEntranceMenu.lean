module

public import SymPlGH.Problem.NativeSource.NativeSourceOneFixedCoupons
public import SymPlGH.Problem.Native.NativeRailRosterProgram

/-!
# The fixed source-one entrance menu

Each original coupon label and each compatible ordered pair of
segment incidences selects one particular paid owner. Placing a
menu entry retains the printed marked graph, ordered ports and
placement of its original occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH.TwoSorted.NativeRailPiece SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {U : Type} {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {N : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData N}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind} {count : ℕ}

/-- The fixed original coupon labels and ordered comparison
incidences. The diagonal is one of the permitted incidences. -/
abbrev EntranceLabel (count : ℕ) (kind : Slot → Kind) :=
  Fin count ⊕ {ij : Slot × Slot // kind ij.1 = kind ij.2}

variable (roster : NativeSourceOneRoster DL DR one original kind)
  (coupons : Fin count → FixedCoupon original kind)

/-- At a fixed label the filled state is the original encoded
coupon or the original paid segment comparison. -/
def entranceState : EntranceLabel count kind → EntranceState source one
  | .inl i => roster.fixedState (coupons i)
  | .inr ij => roster.comparisonState ij.val.1 ij.val.2 ij.property

/-- The original local graph and contour read by each label,
before assigning shared or private placement numbers. -/
def entranceLocalCoupon : EntranceLabel count kind → LocalCoupon P
  | .inl i => (coupons i).localCoupon
  | .inr ij => readCoupon (roster.comparison ij.val.1 ij.val.2 ij.property).2.placed.gadget

/-- These choices take place once for the fixed palette and
segment roster. Each occurrence later just reads its indexed entry. -/
def entranceCompletion (i : EntranceLabel count kind) :
    EntranceCompletion DL DR (roster.entranceState coupons i) :=
  Classical.choice ((roster.entranceState coupons i).nonempty_completion DL DR)

/-- An original occurrence retains its whole printed placement
with the local graph and ordered physical ports of its menu label. -/
structure EntranceOccurrence where
  label : EntranceLabel count kind
  placement : TemplateOccurrence P
  localRead : (placement.1,placement.2.1) = roster.entranceLocalCoupon coupons label

/-- At any one printed occurrence, the selected owner has the
two vacuum laws at that occurrence's literal source-one state. -/
def EntranceOccurrence.completion (o : roster.EntranceOccurrence coupons) :
    EntranceCompletion DL DR (roster.entranceState coupons o.label) :=
  roster.entranceCompletion coupons o.label

end SymPlGH.TwoSorted.NativeSourceOneRoster
