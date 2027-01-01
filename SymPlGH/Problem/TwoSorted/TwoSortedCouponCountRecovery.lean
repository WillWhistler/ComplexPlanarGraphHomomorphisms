module

public import SymPlGH.Problem.TwoSorted.TwoSortedCouponCountQuery
public import SymPlGH.Bridge.Challenge.ChallengeFieldListProduct

/-!
# Exact answer recovery for solved coupon counts

Every count is bounded by the fixed reduced period. The encoded count
selects its power of the fixed bundle scalar, and the product of these
powers divides the ordinary oracle answer.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open scoped BigOperators

abbrev TwoSortedCouponCountRecovery.N := natBitEncoding
open TwoSortedCouponCountRecovery
abbrev TwoSortedCouponCountRecovery.Counts := listBitEncoding N

abbrev TwoSortedCouponCountRecovery.ValueBits (field : ExactFieldPresentation) :=
  valueBitEncoding field.toValueCodecPresentation

def couponScalarEntryProgram (field : ExactFieldPresentation)
    (bound : ℕ) (scale : field.K) :
    Program ℕ field.K N (ValueBits field) :=
  let table := List.ofFn (fun i : Fin (bound + 1) => scale ^ i.val)
  (selectFramedListGetD (ValueBits field) 1).comp
    ((Program.identity N).fanout (constant N (listBitEncoding (ValueBits field)) table))

private theorem couponScalarEntryProgram_run (field : ExactFieldPresentation)
    (bound : ℕ) (scale : field.K) (count : ℕ) (h : count ≤ bound) :
    (couponScalarEntryProgram field bound scale).run count = scale ^ count := by
  change (List.ofFn (fun i : Fin (bound + 1) => scale ^ i.val))[count]?.getD 1 = _
  rw [List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le h), Option.getD_some,
    List.getElem_ofFn]

/-- Each physical count frame pays for one exact factor. -/
def couponCountScalarProgram (field : ExactFieldPresentation) (bound : ℕ) (scale : field.K) :
    Program (CouponCountInput bound) field.K (couponCountBits bound) (ValueBits field) :=
  (bitizedFieldListProductProgram field.toValueCodecPresentation).comp
    ((mapFramedList (couponScalarEntryProgram field bound scale)).comp
      ((projectSecond flaggedPlaneInputBits Counts).restrictInput
        (predicate := fun input =>
          input.2.length = input.1.val.1.val.edges.length ∧ ∀ count ∈ input.2, count ≤ bound)))

private theorem prod_countPowers {K : Type} [Monoid K] (scale : K) (counts : List ℕ) :
    (counts.map (fun n => scale ^ n)).prod = scale ^ counts.sum := by
  induction counts with
  | nil => simp
  | cons n counts ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

set_option backward.isDefEq.respectTransparency false in
/-- Running `couponCountScalarProgram` on `input` returns `scale ^ input.val.2.sum`. -/
@[simp] theorem couponCountScalarProgram_run (field : ExactFieldPresentation)
    (bound : ℕ) (scale : field.K) (input : CouponCountInput bound) :
    (couponCountScalarProgram field bound scale).run input = scale ^ input.val.2.sum := by
  rw [couponCountScalarProgram, Program.comp_run, bitizedFieldListProductProgram_run]
  change (input.val.2.map (couponScalarEntryProgram field bound scale).run).prod = _
  have h : input.val.2.map (couponScalarEntryProgram field bound scale).run =
      input.val.2.map (fun n => scale ^ n) := by
    apply List.map_congr_left
    intro count hcount
    exact couponScalarEntryProgram_run field bound scale count (input.property.2 count hcount)
  rw [h]
  exact prod_countPowers scale input.val.2

/-- Divide the exact ordinary oracle answer by the physical count
product. The division is total on all exact answer words. -/
def couponCountAnswerProgram (field : ExactFieldPresentation) (bound : ℕ) (scale : field.K) :
    Program (CouponCountInput bound × field.K) field.K
      (prodBitEncoding (couponCountBits bound) (ValueBits field)) (ValueBits field) :=
  let answer := projectSecond (couponCountBits bound) (ValueBits field)
  let input := projectFirst (couponCountBits bound) (ValueBits field)
  let scalar := (couponCountScalarProgram field bound scale).comp input
  (bitizedFieldDivisionProgram field.toValueCodecPresentation).comp
    (answer.fanout scalar)

set_option backward.isDefEq.respectTransparency false in
/-- The coupon count answer is the oracle answer divided by the scale to the total count. -/
@[simp] theorem couponCountAnswerProgram_run (field : ExactFieldPresentation)
    (bound : ℕ) (scale : field.K) (input : CouponCountInput bound) (answer : field.K) :
    (couponCountAnswerProgram field bound scale).run (input, answer) =
      answer / scale ^ input.val.2.sum := by
  change (bitizedFieldDivisionProgram field.toValueCodecPresentation).run
    (answer, (couponCountScalarProgram field bound scale).run input) = _
  rw [bitizedFieldDivisionProgram_run, couponCountScalarProgram_run]

end SymPlGH.TwoSorted
