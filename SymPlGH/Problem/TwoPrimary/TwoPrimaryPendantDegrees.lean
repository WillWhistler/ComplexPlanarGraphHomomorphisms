module

public import SymPlGH.Problem.TwoPrimary.TwoPrimaryProjectionPower
public import SymPlGH.Problem.ProductPendantNumbered

/-!
# Degree corrections in the two-primary lift

The powered graph uses the two-power part of the joint edge and mark
period. The final graph replaces each powered occurrence by its fixed
positive CRT bundle. The original shore order and its two-part are
kept in the degree comparisons.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

noncomputable section

/-- A positive power imposing the two-primary projection at the full
joint period of the interaction and the fields. -/
structure TwoPrimaryProjectionPeriod where
  twoExponent : ℕ
  oddPart : ℕ
  odd : Odd oddPart
  power : ℕ
  power_pos : 0 < power
  power_mod_two : power ≡ 1 [MOD 2 ^ twoExponent]
  odd_dvd_power : oddPart ∣ power

namespace TwoPrimaryProjectionPeriod

variable (D : TwoPrimaryProjectionPeriod)

/-- The two-primary part of the period. -/
abbrev twoPeriod : ℕ := 2 ^ D.twoExponent

/-- The full period: the two-primary part times the odd part. -/
abbrev fullPeriod : ℕ := D.twoPeriod * D.oddPart

/-- The two-power part of the period is positive. -/
theorem twoPeriod_pos : 0 < D.twoPeriod := by
  positivity

/-- The full period is positive. -/
theorem fullPeriod_pos : 0 < D.fullPeriod :=
  Nat.mul_pos D.twoPeriod_pos D.odd.pos

/-- Use the positive CRT representative even when one factor has
period one. -/
theorem exists_period (e oddPart : ℕ) (odd : Odd oddPart) :
    ∃ D : TwoPrimaryProjectionPeriod, D.twoExponent = e ∧ D.oddPart = oddPart := by
  obtain ⟨k,positive,two,divides⟩ := exists_positive_twoPrimaryProjectionExponent e oddPart odd
  exact ⟨⟨e,oddPart,odd,k,positive,two,divides⟩,rfl,rfl⟩

/-- The full period divides the power times the two-period. -/
theorem fullPeriod_dvd_power_mul_twoPeriod : D.fullPeriod ∣ D.power * D.twoPeriod := by
  rw [Nat.mul_comm D.power]
  exact Nat.mul_dvd_mul_left _ D.odd_dvd_power

/-- Multiples of the power agree modulo the full period. -/
theorem power_mul_modEq_full {a b : ℕ} (equal : a ≡ b [MOD D.twoPeriod]) :
    D.power * a ≡ D.power * b [MOD D.fullPeriod] :=
  (equal.mul_left' D.power).of_dvd D.fullPeriod_dvd_power_mul_twoPeriod

/-- The target grade order is the two-part of the original shore order
when that order divides the supplied full period. -/
def projectedOrder (sourceOrder : ℕ) : ℕ := sourceOrder.gcd D.twoPeriod

/-- The projected order divides the source order. -/
theorem projectedOrder_dvd_source (sourceOrder : ℕ) :
    D.projectedOrder sourceOrder ∣ sourceOrder := Nat.gcd_dvd_left _ _

/-- The projected order divides the two-period. -/
theorem projectedOrder_dvd_twoPeriod (sourceOrder : ℕ) :
    D.projectedOrder sourceOrder ∣ D.twoPeriod := Nat.gcd_dvd_right _ _

/-- The full original shore order is satisfied after thickening a
vertex neutral at the projected shore order. -/
theorem sourceOrder_dvd_power_mul {sourceOrder degree : ℕ}
    (divides : sourceOrder ∣ D.fullPeriod) (neutral : D.projectedOrder sourceOrder ∣ degree) :
    sourceOrder ∣ D.power * degree := by
  have lift : sourceOrder ∣ D.power * D.projectedOrder sourceOrder := by
    change sourceOrder ∣ D.power * sourceOrder.gcd D.twoPeriod
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) (divides.trans D.fullPeriod_dvd_power_mul_twoPeriod)
  exact lift.trans (Nat.mul_dvd_mul_left _ neutral)

end TwoPrimaryProjectionPeriod

namespace TwoPrimaryPendant

open SymPlGH.TwoSorted.ProductPendant PlanarHom

/-- The second path's root bundle corrects the actual source grade.
The first path always has one edge at the root. -/
def front (period grade : ℕ) : ℕ := period - 1 - grade % period

/-- The front count is at most the period. -/
theorem front_le (period grade : ℕ) : front period grade ≤ period := by
  unfold front
  omega

/-- For a positive period, `1 + front` is the period minus the grade modulo the period. -/
theorem rootDegree_eq {period : ℕ} (positive : 0 < period) (grade : ℕ) :
    1 + front period grade = period - grade % period := by
  have bound := Nat.mod_lt grade positive
  unfold front
  omega

/-- The clone degree is the period plus the grade modulo the period. -/
theorem cloneDegree_eq {period : ℕ} (positive : 0 < period) (grade : ℕ) :
    period - 1 + (period - front period grade) = period + grade % period := by
  have bound := Nat.mod_lt grade positive
  unfold front
  omega

/-- The clone degree `period - 1 + (period - front)` is congruent to the grade modulo the period. -/
theorem cloneDegree_modEq {period : ℕ} (positive : 0 < period) (grade : ℕ) :
    period - 1 + (period - front period grade) ≡ grade [MOD period] := by
  rw [cloneDegree_eq positive grade]
  exact Nat.modulus_add_modEq_iff.mpr (Nat.mod_modEq _ _)

/-- The root degree plus the grade is divisible by the period. -/
theorem rootDegree_add_grade_modEq {period : ℕ} (positive : 0 < period) (grade : ℕ) :
    (1 + front period grade) + grade ≡ 0 [MOD period] := by
  have addResidue :=
    (Nat.ModEq.refl (1 + front period grade)).add (Nat.mod_modEq grade period).symm
  rw [rootDegree_eq positive, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt grade positive))] at addResidue
  rw [rootDegree_eq positive]
  exact addResidue.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl period))

variable (D : TwoPrimaryProjectionPeriod)

/-- Both paths have a fixed positive total width. Their second bundle
is allowed to be empty. -/
def markCode (grade : ℕ) : RootedBipartiteMacro 1 2 (2 * D.twoPeriod) :=
  rooted D.twoPeriod_pos (front_le _ grade)

/-- The oriented mark code is planar. -/
theorem markCode_plane (grade : ℕ) (side : Bool) :
    (VariableRootedBipartiteMacro.oriented ⟨_,markCode D grade⟩ side).Planar := by
  cases side
  · exact macro_leftPlanar D.twoPeriod_pos (front_le _ grade)
  · exact macro_rightPlanar D.twoPeriod_pos (front_le _ grade)

/-- The degrees of the oriented mark code are the site degrees. -/
theorem markCode_degree (grade : ℕ) (side : Bool) (v : PUnit ⊕ (Fin 1 ⊕ Fin 2)) :
    (VariableRootedBipartiteMacro.oriented ⟨_,markCode D grade⟩ side).degree v =
      siteDegree D.twoPeriod (front D.twoPeriod grade) v := by
  cases side
  · exact (rooted_degrees D.twoPeriod_pos (front_le _ grade) v).1
  · exact (rooted_degrees D.twoPeriod_pos (front_le _ grade) v).2

/-- The private clone carries `k` copies of its original mark. In
the thickened graph its degree agrees with that repeated grade
at the whole joint period. -/
theorem markClone_fullPeriod (grade : ℕ) (side : Bool) :
    D.power * (VariableRootedBipartiteMacro.oriented ⟨_,markCode D grade⟩ side).degree
      (.inr (.inl 0)) ≡ D.power * grade [MOD D.fullPeriod] := by
  rw [markCode_degree]
  exact D.power_mul_modEq_full (cloneDegree_modEq D.twoPeriod_pos grade)

/-- The full period divides the power times the degree of each midpoint of the mark code. -/
theorem midpoint_fullPeriod (grade : ℕ) (side : Bool) (v : Fin 2) :
    D.fullPeriod ∣ D.power *
      (VariableRootedBipartiteMacro.oriented ⟨_,markCode D grade⟩ side).degree (.inr (.inr v)) := by
  rw [markCode_degree]
  exact D.fullPeriod_dvd_power_mul_twoPeriod

/-- The root degrees plus the grades sum to zero modulo the two-period. -/
theorem sum_rootDegree_add_grades (grades : List ℕ) :
    (grades.map (fun r => 1 + front D.twoPeriod r)).sum + grades.sum ≡ 0 [MOD D.twoPeriod] := by
  induction grades with
  | nil => exact Nat.ModEq.refl _
  | cons r tail ih =>
    simpa only [List.map_cons,List.sum_cons,add_zero,add_assoc,add_left_comm,add_comm] using
      (rootDegree_add_grade_modEq D.twoPeriod_pos r).add ih

/-- Correct one projected grade for each literal occurrence at a root. -/
theorem neutralRoot_projected {sourceOrder degree : ℕ} (grades : List ℕ)
    (projected : grades.sum ≡ degree [MOD D.projectedOrder sourceOrder]) :
    D.projectedOrder sourceOrder ∣ degree + (grades.map (fun r => 1 + front D.twoPeriod r)).sum := by
  apply Nat.modEq_zero_iff_dvd.mp
  have cancel := (sum_rootDegree_add_grades D grades).of_dvd
    (D.projectedOrder_dvd_twoPeriod sourceOrder)
  rw [add_comm]
  exact (projected.symm.add_left _).trans cancel

/-- A target root of legal projected grade becomes neutral in the
full graph after adding one attachment for each literal occurrence
and applying the positive CRT edge lift. -/
theorem neutralRoot_after_lift {sourceOrder degree : ℕ} (grades : List ℕ)
    (divides : sourceOrder ∣ D.fullPeriod)
    (projected : grades.sum ≡ degree [MOD D.projectedOrder sourceOrder]) :
    sourceOrder ∣ D.power * (degree + (grades.map (fun r => 1 + front D.twoPeriod r)).sum) :=
  D.sourceOrder_dvd_power_mul divides (neutralRoot_projected D grades projected)

end TwoPrimaryPendant
end
end SymPlGH.TwoSorted
