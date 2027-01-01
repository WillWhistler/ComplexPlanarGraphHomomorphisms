module

public import SymPlGH.Complexity.Structured.RationalNonnegativeProgram
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Exact intersection of two directed rational segments

The two rational parameters are computed by determinants. Both must
be in the open unit interval. A successful record also gives the
orientation of the ordered directions in the coordinate chart.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity.Structured

/-- A point of the rational plane. -/
abbrev RationalPlanePoint := ℚ × ℚ
/-- A directed rational segment, given by its two endpoints. -/
abbrev RationalSweptSegment := RationalPlanePoint × RationalPlanePoint
/-- A crossing record: two rational parameters and a flag. -/
abbrev RationalSweptCrossing := ℚ × (ℚ × Bool)

abbrev Q_numericRationalSegmentCrossing := ratBitEncoding
abbrev B_numericRationalSegmentCrossing := boolBitEncoding
abbrev NumericRationalSegmentCrossing.P := prodBitEncoding Q_numericRationalSegmentCrossing Q_numericRationalSegmentCrossing
open NumericRationalSegmentCrossing
abbrev NumericRationalSegmentCrossing.Two := prodBitEncoding P P
/-- The bit encoding of directed rational segments. -/
abbrev rationalSweptSegmentEncoding := Two
abbrev Cross := prodBitEncoding Q_numericRationalSegmentCrossing (prodBitEncoding Q_numericRationalSegmentCrossing B_numericRationalSegmentCrossing)
/-- The bit encoding of crossing records. -/
abbrev rationalSweptCrossingEncoding := Cross
abbrev NumericRationalSegmentCrossing.Input := prodBitEncoding Two Two

/-- The difference of two rational points. -/
def rationalPlaneDifference (x y : RationalPlanePoint) : RationalPlanePoint := (x.1-y.1,x.2-y.2)

/-- The cross product `x₁ y₂ - x₂ y₁` of two rational vectors. -/
def rationalPlaneCross (x y : RationalPlanePoint) : ℚ := x.1*y.2-x.2*y.1

/-- Subtract two exact rational chart points. -/
noncomputable def rationalPlaneDifferenceProgram :
    Program (RationalPlanePoint × RationalPlanePoint) RationalPlanePoint Two P := by
  let first := projectFirst P P
  let second := projectSecond P P
  let sub := fun (p : Program RationalPlanePoint ℚ P Q_numericRationalSegmentCrossing) =>
    rationalSubtraction.comp ((p.comp first).fanout (p.comp second))
  exact (sub (projectFirst Q_numericRationalSegmentCrossing Q_numericRationalSegmentCrossing)).fanout (sub (projectSecond Q_numericRationalSegmentCrossing Q_numericRationalSegmentCrossing))

/-- The program computes the difference of two rational points. -/
@[simp] theorem rationalPlaneDifferenceProgram_run (x y : RationalPlanePoint) :
    rationalPlaneDifferenceProgram.run (x,y) = rationalPlaneDifference x y := by
  simp [rationalPlaneDifferenceProgram,rationalPlaneDifference]

/-- The signed determinant of two exact rational chart directions. -/
noncomputable def rationalPlaneCrossProgram :
    Program (RationalPlanePoint × RationalPlanePoint) ℚ Two Q_numericRationalSegmentCrossing := by
  let first := projectFirst P P
  let second := projectSecond P P
  let x₁ := (projectFirst Q_numericRationalSegmentCrossing Q_numericRationalSegmentCrossing).comp first
  let x₂ := (projectSecond Q_numericRationalSegmentCrossing Q_numericRationalSegmentCrossing).comp first
  let y₁ := (projectFirst Q_numericRationalSegmentCrossing Q_numericRationalSegmentCrossing).comp second
  let y₂ := (projectSecond Q_numericRationalSegmentCrossing Q_numericRationalSegmentCrossing).comp second
  exact rationalSubtraction.comp ((rationalMultiplication.comp (x₁.fanout y₂)).fanout
    (rationalMultiplication.comp (x₂.fanout y₁)))

/-- The program computes the cross product of two rational points. -/
@[simp] theorem rationalPlaneCrossProgram_run (x y : RationalPlanePoint) :
    rationalPlaneCrossProgram.run (x,y) = rationalPlaneCross x y := by
  simp [rationalPlaneCrossProgram,rationalPlaneCross]

noncomputable def rationalStrictLessProgram : Program (ℚ × ℚ) Bool P B_numericRationalSegmentCrossing :=
  (ofFiniteDomain B_numericRationalSegmentCrossing B_numericRationalSegmentCrossing Bool.not).comp (rationalNonnegativeProgram.comp rationalSubtraction)

@[simp] theorem rationalStrictLessProgram_run (x y : ℚ) :
    rationalStrictLessProgram.run (x,y) = decide (x < y) := by
  rw [rationalStrictLessProgram,Program.comp_run,Program.comp_run,rationalSubtraction_run,rationalNonnegativeProgram_run,
    ofFiniteDomain_run]
  apply Bool.eq_iff_iff.mpr
  simp [sub_nonneg,not_le]

noncomputable def andBits : Program (Bool × Bool) Bool (prodBitEncoding B_numericRationalSegmentCrossing B_numericRationalSegmentCrossing) B_numericRationalSegmentCrossing :=
  ofFiniteDomain _ _ (fun bits => bits.1 && bits.2)

noncomputable def unitIntervalTest : Program ℚ Bool Q_numericRationalSegmentCrossing B_numericRationalSegmentCrossing := by
  let x := Program.identity Q_numericRationalSegmentCrossing
  let above := rationalStrictLessProgram.comp ((constant Q_numericRationalSegmentCrossing Q_numericRationalSegmentCrossing 0).fanout x)
  let below := rationalStrictLessProgram.comp (x.fanout (constant Q_numericRationalSegmentCrossing Q_numericRationalSegmentCrossing 1))
  exact andBits.comp (above.fanout below)

@[simp] theorem unitIntervalTest_run (x : ℚ) :
    unitIntervalTest.run x = (decide (0 < x) && decide (x < 1)) := by
  simp [unitIntervalTest,andBits]

/-- Return the two strict contact parameters and the positive-determinant
bit. Division by zero gives zero parameters, rejected by the interval test. -/
def rationalSegmentCrossing (p q : RationalSweptSegment) : Option RationalSweptCrossing :=
  let u := rationalPlaneDifference p.2 p.1
  let v := rationalPlaneDifference q.2 q.1
  let w := rationalPlaneDifference q.1 p.1
  let d := rationalPlaneCross u v
  let s := rationalPlaneCross w v / d
  let t := rationalPlaneCross w u / d
  if (decide (0<s) && decide (s<1)) && (decide (0<t) && decide (t<1)) then
    some (s,t,decide (0<d)) else none

/-- The test and the two contact clocks use fixed rational arithmetic
circuits on the encoded segment endpoints. -/
noncomputable def rationalSegmentCrossingProgram :
    Program (RationalSweptSegment × RationalSweptSegment) (Option RationalSweptCrossing)
      Input (optionBitEncoding Cross) := by
  let p := projectFirst Two Two
  let q := projectSecond Two Two
  let point := projectFirst P P
  let finish := projectSecond P P
  let sub := fun (x y : Program _ RationalPlanePoint Input P) => rationalPlaneDifferenceProgram.comp (x.fanout y)
  let u := sub (finish.comp p) (point.comp p)
  let v := sub (finish.comp q) (point.comp q)
  let w := sub (point.comp q) (point.comp p)
  let d := rationalPlaneCrossProgram.comp (u.fanout v)
  let times := fun x => rationalDivision.comp ((rationalPlaneCrossProgram.comp (w.fanout x)).fanout d)
  let s := times v
  let t := times u
  let positive := rationalStrictLessProgram.comp ((constant Input Q_numericRationalSegmentCrossing 0).fanout d)
  let success := (optionSome Cross).comp (s.fanout (t.fanout positive))
  let failure := constant Input (optionBitEncoding Cross) none
  let live := andBits.comp ((unitIntervalTest.comp s).fanout (unitIntervalTest.comp t))
  exact (selectByBool (optionBitEncoding Cross)).comp (live.fanout (success.fanout failure))

/-- The program computes the crossing of two rational segments. -/
@[simp] theorem rationalSegmentCrossingProgram_run (p q : RationalSweptSegment) :
    rationalSegmentCrossingProgram.run (p,q) = rationalSegmentCrossing p q := by
  simp [rationalSegmentCrossingProgram,rationalSegmentCrossing,andBits]

end SymPlGH.Source
