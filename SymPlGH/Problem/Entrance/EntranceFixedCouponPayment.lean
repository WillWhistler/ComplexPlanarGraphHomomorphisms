module

public import SymPlGH.Problem.CompletedEntrancePaidRead
public import SymPlGH.Problem.NativeRight.NativeRightEntranceMenuRead
public import SymPlGH.Problem.Entrance.EntrancePaidTemplateRows

/-!
# Read the paid completion of a fixed old coupon

The two original vacuum sources restore this coupon on its own
ordered cuts. Its field factor is the fired payment of the same
chosen owner, with the input and output chart gauges retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu
open scoped Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : NativeUniformCodeModel R false lc embed} {Q : NativeUniformCodeModel R true rc embed}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData Q}
  {Kind Slot : Type} [Fintype Kind] [Fintype Slot]
  {original : Kind → NativeOriginalSegment source} {kind : Slot → Kind}
  (roster : NativeSourceOneRoster DL DR one original kind) {n : ℕ} (coupons : Fin n → FixedCoupon original kind)

abbrev inputCut (index : Fin n) := roster.encoding (coupons index).input
abbrev outputCut (index : Fin n) := roster.encoding (coupons index).output

/-- Read the actual fired marked graph at the fixed coupon's original
directed input and output cuts. -/
def completedFixedCouponTable (index : Fin n) :
    Matrix (Fin (outputCut roster coupons index).arity → Fin l ⊕ Fin r)
      (Fin (inputCut roster coupons index).arity → Fin l ⊕ Fin r) P.field.K :=
  fun y x => (roster.entranceCompletion coupons (.inl index)).firedPayment.placed.table
    (Fin.append y (x ∘ Fin.rev)) Fin.elim0

/-- The actual fixed coupon completion has the original matrix with
its literal fired payment and original incidence inclusions. -/
theorem completedFixedCouponTable_map (index : Fin n) :
    let original := coupons index
    let X := roster.encoding original.input
    let Y := roster.encoding original.output
    let J := roster.entranceCompletion coupons (.inl index)
    (roster.completedFixedCouponTable coupons index).map embed =
      (embed (J.firedPayment.scale : P.field.K) * (↑(Y.encoded.cut.gauge / X.encoded.cut.gauge) : ℂ)) •
        (Y.ambientInclusion * original.value * X.ambientInclusionᴴ) := by
  intro original X Y J
  let paid := roster.encodeFixedCoupon original
  ext y x
  let pins := Fin.append y (x ∘ Fin.rev)
  have fired := congrFun (congrFun J.firedPayment_table pins) Fin.elim0
  change (paid.scale : P.field.K) * J.firedPayment.placed.table pins Fin.elim0 =
      (J.firedPayment.scale : P.field.K) * paid.bend.placed.table pins Fin.elim0 at fired
  rw [show pins = Fin.append y (x ∘ Fin.rev) from rfl,NativePacketCut.PaidMap.bend_table] at fired
  have cross := congrArg embed fired
  simp only [map_mul] at cross
  have table := congrFun (congrFun (X.encodeCoupon_table_map Y original.payment) y) x
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul] at table ⊢
  apply mul_left_cancel₀ ((map_ne_zero embed).mpr paid.scale.ne_zero)
  change embed (paid.scale : P.field.K) * embed (J.firedPayment.placed.table pins Fin.elim0) = _
  rw [cross]
  change embed (paid.placed.table y x) =
    (embed (paid.scale : P.field.K) * (↑(Y.encoded.cut.gauge / X.encoded.cut.gauge) : ℂ)) *
      (Y.ambientInclusion * original.value * X.ambientInclusionᴴ) y x at table
  rw [table]
  ring

private abbrev Words := listBitEncoding templateSocketBits
private abbrev Receipt (P : Presentation l r) := prodBitEncoding (localCouponBits P) (paidEntranceFieldBits P)

/-- The actual pre-fired old coupon and its exact factor form a single
fixed menu receipt. The vacuum inputs are already sewn in this graph. -/
def completedFixedCouponReceipt (index : Fin n) : LocalCoupon P × P.field.K :=
  let paid := (roster.entranceCompletion coupons (.inl index)).firedPayment
  (readCoupon paid.placed.gadget,(paid.scale : P.field.K))

end SymPlGH.TwoSorted.NativeSourceOneRoster
