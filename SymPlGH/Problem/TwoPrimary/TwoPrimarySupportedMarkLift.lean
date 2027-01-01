module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryPendantMarked

/-!
# The two-primary mark lift from the original supported reads
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open scoped Classical

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (period : TwoPrimaryProjectionPeriod)
  (powered : TwoPrimaryPoweredBlock m n period.twoPeriod (fun i j => P.block i j ^ period.power))

abbrev TwoPrimarySupportedMarkLift.Colour (side : Bool) (a : Fin m) (x : Fin n) :=
  (powered.onShore side).rowNumber.symm (a,x)
open TwoPrimarySupportedMarkLift

abbrev Gauge (side : Bool) (a : Fin m) (x : Fin n) :=
  (powered.onShore side).leftGauge (Colour period powered side a x)

abbrev Datum (side : Bool) (mark : ShoreMark P side) (a : Fin m) (x : Fin n) :=
  (numberedMarkTable P side mark (Colour period powered side a x)) ^ period.power *
    Gauge period powered side a x ^ (R.shoreGrade side mark)

theorem gauge_live (side : Bool) (a : Fin m) (x : Fin n) :
    Gauge period powered side a x ≠ 0 := by
  intro zero
  have root : Gauge period powered side a x ^ period.twoPeriod = 1 :=
    (powered.onShore side).leftRoot _
  rw [zero,zero_pow period.twoPeriod_pos.ne'] at root
  exact zero_ne_one root

set_option backward.isDefEq.respectTransparency false in
/-- Choose the projected table from one supported original fibre.
Constancy of the neutral datum gives the residual gauge law.
Constancy of the marked datum determines the table on every retained
colour, including zero entries. The source charts and labels are kept. -/
def ofSupportedReads
    (entryExponent : ℕ) (entry_le : entryExponent ≤ period.twoExponent)
    (coreRoot : ∀ x y, powered.core x y ^ (2 ^ entryExponent) = 1)
    (gaugeRoot : ∀ side i, (powered.onShore side).leftGauge i ^ (2 ^ entryExponent) = 1)
    (orderDivides : ∀ side, R.shoreOrder side ∣ period.fullPeriod)
    (reference : Bool → Fin m)
    (neutral : ∀ side a x, Gauge period powered side a x ^ period.projectedOrder (R.shoreOrder side) =
      Gauge period powered side (reference side) x ^ period.projectedOrder (R.shoreOrder side))
    (support : (side : Bool) → ShoreMark P side → Finset (Fin m))
    (nonempty : ∀ side mark, (support side mark).Nonempty)
    (off : ∀ side mark a x, a ∉ support side mark → numberedMarkTable P side mark (Colour period powered side a x) = 0)
    (constantOnSupport : ∀ side mark a b x, a ∈ support side mark → b ∈ support side mark →
      Datum (R := R) period powered side mark a x = Datum (R := R) period powered side mark b x) :
    TwoPrimaryMarkLift (m := m) (n := n) P R where
  period := period
  powered := powered
  entryExponent := entryExponent
  entryExponent_le := entry_le
  coreRoot := coreRoot
  gaugeRoot := gaugeRoot
  orderDivides := orderDivides
  reference := reference
  gaugeRatioRoot side i := by
    let a := ((powered.onShore side).rowNumber i).1
    let x := ((powered.onShore side).rowNumber i).2
    have numbered : Colour period powered side a x = i := (powered.onShore side).rowNumber.symm_apply_apply i
    change (((powered.onShore side).leftGauge i) / Gauge period powered side (reference side) x) ^
      period.projectedOrder (R.shoreOrder side) = 1
    calc
      _ = (Gauge period powered side a x / Gauge period powered side (reference side) x) ^
          period.projectedOrder (R.shoreOrder side) :=
        congrArg (fun j => (((powered.onShore side).leftGauge j) / Gauge period powered side (reference side) x) ^
          period.projectedOrder (R.shoreOrder side)) numbered.symm
      _ = 1 := by
        rw [div_pow,neutral,div_self (pow_ne_zero _ (gauge_live period powered side (reference side) x))]
  discardedSupport := support
  discardedNonempty := nonempty
  projectedField side mark x :=
    Datum (R := R) period powered side mark (Classical.choose (nonempty side mark)) x /
      Gauge period powered side (reference side) x ^ (R.shoreGrade side mark)
  fieldRead side mark a x := by
    change Datum (R := R) period powered side mark a x =
      if a ∈ support side mark then
        (Datum (R := R) period powered side mark (Classical.choose (nonempty side mark)) x /
          Gauge period powered side (reference side) x ^ (R.shoreGrade side mark)) *
          Gauge period powered side (reference side) x ^ (R.shoreGrade side mark)
      else 0
    by_cases present : a ∈ support side mark
    · rw [ite_eq_left present,div_mul_cancel₀ _ (pow_ne_zero _ (gauge_live period powered side (reference side) x))]
      exact constantOnSupport side mark a _ x present (Classical.choose_spec (nonempty side mark))
    · rw [ite_eq_right present]
      simp only [Datum,off side mark a x present,zero_pow period.power_pos.ne',zero_mul]

end SymPlGH.TwoSorted.TwoPrimaryMarkLift
