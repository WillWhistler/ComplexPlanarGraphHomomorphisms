module

public import SymPlGH.Problem.NativeCheckerboard.NativeCheckerboardSiteRosterNames

/-!
# Original coupon data through a checkerboard site extension

The split and head introduced by one extension form the first
two positions. Each coupon in the old tail keeps its original
marked graph and contour numbering, with only its shared wire
names shifted by one stage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record.CheckerboardSiteCoupon

open SymPlGH.TwoSorted MarkedRectangularOperator NativeRailPiece SymPlGH.Record.CheckerboardBodyWire
open SymPlGH.TwoSorted.MarkedRectangularOperator.CheckerboardSiteCouponMenu

/-- The coupons of the body: split and head coupons and the tail. -/
abbrev BodyCoupon (n : ℕ) := (Fin n × Bool) ⊕ Fin 1

/-- A coupon of the body as a coupon of the next body. -/
def advanceCoupon {n : ℕ} : BodyCoupon n → BodyCoupon (n+1)
  | .inl (i,tag) => .inl (i.succ,tag)
  | .inr i => .inr i

theorem advance_width {n : ℕ} (c : BodyCoupon n) :
    width (.inr c) = width (.inr (advanceCoupon c)) := by
  rcases c with ⟨i,_ | _⟩ | _ <;> rfl

/-- The ports of a coupon are the ports of its advanced coupon. -/
def advancePort {n : ℕ} (c : BodyCoupon n) :
    Port (.inr c) ≃ Port (.inr (advanceCoupon c)) :=
  finCongr (advance_width c)

/-- The role of an advanced port of an advanced coupon is the advanced role of the original port. -/
theorem advance_role {n : ℕ} (c : BodyCoupon n) (p : Port (.inr c)) :
    role (.inr (advanceCoupon c)) (advancePort c p) = (role (.inr c) p).map advance := by
  rcases c with ⟨i,_ | _⟩ | j
  · fin_cases p <;> rfl
  · fin_cases p <;> rfl
  · fin_cases p <;> rfl

abbrev NativeCheckerboardSiteAdvance.localRead {l r : ℕ} {P : Presentation l r} (row : TemplateOccurrence P) :=
  (row.1,row.2.1)
open NativeCheckerboardSiteAdvance

/-- No local graph number, original mark word or contour entry
changes when the corresponding coupon moves one stage into the tail. -/
theorem advance_local_read {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
    {grade leaf : R.PortCurrent} (D : CheckerboardSiteCouponMenu R side false grade leaf)
    (c : BodyCoupon n) :
    localRead ((names D (n+1)).literalTemplate (.inr (advanceCoupon c))) =
      localRead ((names D n).literalTemplate (.inr c)) := by
  rcases c with ⟨i,_ | _⟩ | j
  · simp only [advanceCoupon,split_template]
    have stage : n+1-1-i.succ.val = n-1-i.val := by simp only [Fin.val_succ]; omega
    unfold localRead
    change readCoupon (D.splitAt (n+1-1-i.succ.val)).gadget =
      readCoupon (D.splitAt (n-1-i.val)).gadget
    rw [stage]
  · simp only [advanceCoupon,head_template]
    rfl
  · simp only [advanceCoupon,last_head_template]
    rfl

end SymPlGH.Record.CheckerboardSiteCoupon
