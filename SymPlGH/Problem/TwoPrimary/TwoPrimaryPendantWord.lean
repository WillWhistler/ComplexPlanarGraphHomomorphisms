module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryPendantMarked

/-!
# Reading a legal target word after the mark lift

Each mark occurrence has its own private clone. The total degree
correction and the residual gauge law collapse the product to the
projected field at the retained colour. At an unmarked open
terminal only a fixed, charge-dependent diagonal gauge remains.
-/

@[expose] public section

namespace SymPlGH.TwoSorted.TwoPrimaryMarkLift

open PlanarHom SymPlGH.TwoSorted.ProductPendant
open scoped BigOperators Classical

noncomputable section

variable {q m n : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : TwoPrimaryMarkLift (m := m) (n := n) P R)

/-- The retained value of a literal product of projected generators. -/
def projectedWordValue (side : Bool) (word : List (ShoreMark P side)) (x : Fin n) : P.field.K :=
  (word.map (fun mark => D.projectedField side mark x)).prod

/-- The product of private multiplicities, one for each occurrence of
a mark, even when their discarded supports have empty intersection. -/
def wordScale (side : Bool) (word : List (ShoreMark P side)) : ℕ :=
  (word.map (D.markScale side)).prod

/-- Word scales are positive. -/
theorem wordScale_pos (side : Bool) (word : List (ShoreMark P side)) (positive : 0 < q) :
    0 < D.wordScale side word := by
  induction word with
  | nil => exact Nat.zero_lt_one
  | cons mark word ih => exact Nat.mul_pos (D.markScale_pos side mark positive) ih

/-- The number of new root incidences at the powered graph stage. -/
def wordCorrection (side : Bool) (word : List (ShoreMark P side)) : ℕ :=
  (word.map (fun mark => 1 + TwoPrimaryPendant.front D.period.twoPeriod (R.shoreGrade side mark))).sum

/-- The private sum for one actual marked, numbered source graph. -/
def attachedMarkValue (side : Bool) (mark : ShoreMark P side) (root : Fin q) : P.field.K :=
  rootedWeightedValue ((D.markedPendant side mark).code.oriented side)
    (symmetricBlock P.block) (numberedMacroWeight (D.markedPendant side mark))
    (numberedColour q side (.inl root))

/-- The word correction plus the grade is divisible by the two-period. -/
theorem wordCorrection_add_grade (side : Bool) (word : List (ShoreMark P side)) :
    D.wordCorrection side word + EffectiveProduct.markGrade R side word ≡ 0 [MOD D.period.twoPeriod] := by
  simpa only [wordCorrection,EffectiveProduct.markGrade,List.map_map,Function.comp_def] using
    TwoPrimaryPendant.sum_rootDegree_add_grades D.period (word.map (R.shoreGrade side))

/-- If the mark grade is the degree modulo the projected order, the shore order divides the period
    power times the corrected degree. -/
theorem sourceRoot_legal (side : Bool) (word : List (ShoreMark P side)) (degree : ℕ)
    (legal : EffectiveProduct.markGrade R side word ≡ degree [MOD D.projectedOrder side]) :
    R.shoreOrder side ∣ D.period.power * (degree + D.wordCorrection side word) := by
  simpa only [wordCorrection,EffectiveProduct.markGrade,List.map_map,Function.comp_def] using
    TwoPrimaryPendant.neutralRoot_after_lift D.period (word.map (R.shoreGrade side))
      (D.orderDivides side) legal

private theorem attached_product_read (side : Bool) (word : List (ShoreMark P side)) (root : Fin q) :
    (word.map (fun mark => D.attachedMarkValue side mark root)).prod =
      (D.wordScale side word : P.field.K) *
        D.gauge side root ^ (D.wordCorrection side word) *
        D.phase side (D.retained side root) ^ (EffectiveProduct.markGrade R side word) *
        D.projectedWordValue side word (D.retained side root) := by
  induction word with
  | nil => simp [wordScale,wordCorrection,EffectiveProduct.markGrade,projectedWordValue]
  | cons mark word ih =>
    simp only [List.map_cons,List.prod_cons,wordScale,wordCorrection,EffectiveProduct.markGrade,
      projectedWordValue,List.sum_cons,Nat.cast_mul,pow_add] at ih ⊢
    rw [ih]
    unfold attachedMarkValue
    rw [D.markedPendant_read]
    ring

/-- The terminal phase is computed from the fixed residue alone. -/
theorem gaugeRatio_pow_congr (side : Bool) (root : Fin q) {a b : ℕ}
    (equal : a ≡ b [MOD D.projectedOrder side]) :
    (D.gauge side root / D.phase side (D.retained side root)) ^ a =
      (D.gauge side root / D.phase side (D.retained side root)) ^ b :=
  pow_eq_pow_of_modEq equal (D.gaugeRatioRoot side root)

/-- At the reference row, the ratio of gauge to phase is 1 in every power. -/
theorem gaugeRatio_pow_reference (side : Bool) (x : Fin n) (degree : ℕ) :
    let root := (D.powered.onShore side).rowNumber.symm (D.reference side,x)
    (D.gauge side root / D.phase side (D.retained side root)) ^ degree = 1 := by
  dsimp only
  have retained : D.retained side ((D.powered.onShore side).rowNumber.symm (D.reference side,x)) = x := by
    simp only [retained,Equiv.apply_symm_apply]
  rw [retained]
  change (D.phase side x / D.phase side x) ^ _ = 1
  rw [div_self (D.phase_ne_zero side x),one_pow]

/-- Degrees congruent modulo the projected order give period power multiples congruent modulo the
    shore order. -/
theorem terminalDegree_congr (side : Bool) {a b : ℕ} (equal : a ≡ b [MOD D.projectedOrder side]) :
    D.period.power * a ≡ D.period.power * b [MOD R.shoreOrder side] :=
  (equal.mul_left' D.period.power).of_dvd
    (D.period.sourceOrder_dvd_power_mul (D.orderDivides side) (dvd_refl _))

/-- After reading all private source graphs, a legal host word
contributes exactly the projected field times the reference-phase
power for its original incidence degree. -/
theorem attached_word_read (side : Bool) (word : List (ShoreMark P side))
    (root : Fin q) (degree : ℕ)
    (legal : EffectiveProduct.markGrade R side word ≡ degree [MOD D.projectedOrder side]) :
    D.gauge side root ^ degree * (word.map (fun mark => D.attachedMarkValue side mark root)).prod =
      (D.wordScale side word : P.field.K) * D.phase side (D.retained side root) ^ degree *
        D.projectedWordValue side word (D.retained side root) := by
  let x := D.retained side root
  let correction := D.wordCorrection side word
  let grade := EffectiveProduct.markGrade R side word
  have projected : D.projectedOrder side ∣ degree + correction := by
    simpa only [correction,wordCorrection,EffectiveProduct.markGrade,List.map_map,Function.comp_def] using
      TwoPrimaryPendant.neutralRoot_projected D.period (word.map (R.shoreGrade side)) legal
  have ratio : (D.gauge side root / D.phase side x) ^ (degree + correction) = 1 := by
    have same := D.gaugeRatio_pow_congr side root (Nat.modEq_zero_iff_dvd.mpr projected)
    simpa only [pow_zero] using same
  have exchange : D.gauge side root ^ (degree + correction) = D.phase side x ^ (degree + correction) := by
    rw [div_pow] at ratio
    exact (div_eq_one_iff_eq (pow_ne_zero _ (D.phase_ne_zero side x))).mp ratio
  have period : correction + grade ≡ 0 [MOD D.period.twoPeriod] :=
    D.wordCorrection_add_grade side word
  have cancel : D.phase side x ^ ((degree + correction) + grade) = D.phase side x ^ degree := by
    rw [Nat.add_assoc]
    exact pow_eq_pow_of_modEq (by simpa only [Nat.add_zero] using period.add_left degree)
      (D.phase_root side x)
  calc
    _ = (D.wordScale side word : P.field.K) * D.gauge side root ^ (degree + correction) *
        D.phase side x ^ grade * D.projectedWordValue side word x := by
      rw [D.attached_product_read,pow_add]
      ring
    _ = _ := by
      rw [exchange,mul_assoc _ (D.phase side x ^ _) (D.phase side x ^ _),← pow_add,cancel]

end
end SymPlGH.TwoSorted.TwoPrimaryMarkLift
