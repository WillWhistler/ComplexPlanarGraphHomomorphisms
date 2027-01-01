module

public import SymPlGH.Problem.TwoSorted.TwoSortedEffectiveShifts
public import SymPlGH.Problem.TwoPrimary.TwoPrimaryProjectionPower
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Two-primary normalized shifts at their original grades

A positive CRT power removes the odd part of a shift's value
period and is one at the original degree modulus. The resulting
shift still has a literal word and rooted occurrence witness.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NormalizedEffectiveShift

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {grade : ZMod (R.shoreOrder side)}

/-- Any normalized effective shift at a two-primary degree modulus
has a positive-power realization of two-primary order at the same
grade and reference colour. -/
theorem exists_twoPrimary (S : NormalizedEffectiveShift R side grade)
    {width : ℕ} (divides : R.shoreOrder side ∣ 2 ^ width) :
    ∃ T : NormalizedEffectiveShift R side grade, ∃ n : ℕ, T.order = 2 ^ n := by
  obtain ⟨n,oddPart,odd,order⟩ := Nat.exists_eq_two_pow_mul_odd S.positive.ne'
  obtain ⟨e,_,sameGrade,killsOdd⟩ := exists_positive_twoPrimaryProjectionExponent width oddPart odd
  have castOne : (e : ZMod (R.shoreOrder side)) = 1 := by
    rw [← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (sameGrade.of_dvd divides)
  have actual : Effective R side grade (S.product.value ^ e) := by
    simpa only [S.residue,nsmul_eq_mul,castOne,one_mul] using (Effective.of_product S.product).pow e
  obtain ⟨W,c,cLive,readGrade,read⟩ := actual
  have coord (x : Colour l r side) : S.product.value x ^ e = c * W.value x :=
    congrFun read x
  have live (x : Colour l r side) : W.value x ≠ 0 := by
    intro dead
    exact pow_ne_zero _ (S.nonzero x) ((coord x).trans (by rw [dead,mul_zero]))
  have normalized (x : Colour l r side) :
      W.value x / W.value S.base = S.table x ^ e := by
    rw [table,div_pow,coord,coord,mul_div_mul_left _ _ cLive]
  refine ⟨⟨W,readGrade,S.base,live,2 ^ n,by positivity,fun x => ?_⟩,n,rfl⟩
  have dividesOrder : S.order ∣ e * (2 ^ n : ℕ) := by
    rw [order,Nat.mul_comm e]
    exact Nat.mul_dvd_mul_left _ killsOdd
  rw [normalized,← pow_mul]
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one (S.periodic x)).trans dividesOrder)

end SymPlGH.TwoSorted.NormalizedEffectiveShift
