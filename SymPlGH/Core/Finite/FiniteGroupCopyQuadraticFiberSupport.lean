module

public import SymPlGH.Core.Finite.FiniteGroupCopyCoordinateFiberSum

/-!
# Radical support of a partial quadratic sum

For a quadratic phase on a finite additive group, summing over a
subgroup gives a function supported where the translated phase has
trivial character on the vertical radical. This is the support part
of quadratic pushforward; it does not identify the resulting
phase on the horizontal support coset.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {q : L → ℂ}

/-- Membership in the phase radical can be checked in the complex
polarization rather than its circle-valued wrapper. -/
theorem GroupCopyQuadraticPhase.mem_radical_iff_polar
    (hq : GroupCopyQuadraticPhase L q) (r : L) :
    r ∈ hq.radical ↔
      ∀ y : L, groupCopyPolarization L q r y = 1 := by
  rw [GroupCopyQuadraticPhase.radical,
    mem_groupQuadraticRadical_iff]
  constructor
  · intro hr y
    have h := congrArg (fun z : Circle => (z : ℂ)) (hr y)
    simpa only [groupCopyCirclePhase_polar_coe,
      Circle.coe_one] using h
  · intro hr y
    apply Circle.coe_injective
    simpa only [groupCopyCirclePhase_polar_coe,
      Circle.coe_one] using hr y

/-- Every normalized affine translate of a quadratic phase has the
same polarization. -/
theorem GroupCopyQuadraticPhase.shift_polar_eq
    (hq : GroupCopyQuadraticPhase L q) (a x y : L) :
    groupCopyPolarization L (groupCopyShiftPhase q a) x y =
      groupCopyPolarization L q x y := by
  have h := groupPolar_shiftPhase_eq hq.toUnits
    hq.secondDerivative_constant a x y
  apply congrArg (fun z : ℂˣ => z.val) at h
  simpa only [hq.shift_polar_toUnits_val,
    hq.groupPolar_toUnits_val] using h

/-- Restrict a quadratic phase to a vertical subgroup. -/
theorem GroupCopyQuadraticPhase.restrict
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) :
    GroupCopyQuadraticPhase H (fun h => q h.val) :=
  hq.comp H.subtype

/-- The translated vertical phase has the same radical as the
untranslated vertical phase. -/
theorem GroupCopyQuadraticPhase.vertical_shift_radical_eq
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) (a : L) :
    ((hq.shift a).restrict H).radical =
      (hq.restrict H).radical := by
  ext r
  rw [((hq.shift a).restrict H).mem_radical_iff_polar,
    (hq.restrict H).mem_radical_iff_polar]
  exact forall_congr' fun y => by
    have hpolar : groupCopyPolarization H
        (fun h => groupCopyShiftPhase q a h.val) r y =
        groupCopyPolarization H (fun h => q h.val) r y := by
      simpa only [groupCopyPolarization,
        AddSubgroup.coe_add] using hq.shift_polar_eq a r.val y.val
    rw [hpolar]

/-- The affine shift phase is the original phase times its polar
character with the shift point. -/
theorem GroupCopyQuadraticPhase.shift_phase_eq_mul_polar
    (hq : GroupCopyQuadraticPhase L q) (a x : L) :
    groupCopyShiftPhase q a x =
      q x * groupCopyPolarization L q a x := by
  unfold groupCopyShiftPhase groupCopyPolarization
  field_simp [hq.ne_zero a, hq.ne_zero x]

/-- A partial sum of a quadratic phase is a nonzero scalar times
the complete Gauss sum of its translated vertical phase. -/
theorem GroupCopyQuadraticPhase.vertical_sum_eq_gauss
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) [Fintype H] (a : L) :
    (∑ h : H, q (a + h.val)) =
      q a * ∑ h : H, groupCopyShiftPhase q a h.val := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  unfold groupCopyShiftPhase
  field_simp [hq.ne_zero a]

/-- The exact nonvanishing criterion for a vertical quadratic sum.
The radical is fixed across all visible coordinates; only the
character equation changes. -/
theorem GroupCopyQuadraticPhase.vertical_sum_ne_zero_iff
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) [Fintype H] (a : L) :
    (∑ h : H, q (a + h.val)) ≠ 0 ↔
      ∀ r ∈ (hq.restrict H).radical,
        q r.val * groupCopyPolarization L q a r.val = 1 := by
  rw [hq.vertical_sum_eq_gauss H a,
    mul_ne_zero_iff]
  have hgauss := ((hq.shift a).restrict H).sum_ne_zero_iff_radical_phase_one
  rw [hq.vertical_shift_radical_eq H a] at hgauss
  constructor
  · intro h r hr
    have hphase := hgauss.mp h.2 r hr
    simpa only [hq.shift_phase_eq_mul_polar] using hphase
  · intro h
    refine ⟨hq.ne_zero a, hgauss.mpr ?_⟩
    intro r hr
    simpa only [hq.shift_phase_eq_mul_polar] using h r hr

/-- The polarization is nonzero at every pair of inputs. -/
theorem GroupCopyQuadraticPhase.polar_ne_zero
    (hq : GroupCopyQuadraticPhase L q) (x y : L) :
    groupCopyPolarization L q x y ≠ 0 := by
  unfold groupCopyPolarization
  exact div_ne_zero (hq.ne_zero (x + y))
    (mul_ne_zero (hq.ne_zero x) (hq.ne_zero y))

/-- The homogeneous subgroup on which the vertical radical character
does not change. -/
def GroupCopyQuadraticPhase.verticalNoncancellationSubgroup
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) : AddSubgroup L where
  carrier := {a | ∀ r ∈ (hq.restrict H).radical,
    groupCopyPolarization L q a r.val = 1}
  zero_mem' := by
    intro r hr
    simp [groupCopyPolarization, hq.at_zero, hq.ne_zero r.val]
  add_mem' := by
    intro x y hx hy r hr
    rw [hq.polar_add_left, hx r hr, hy r hr, one_mul]
  neg_mem' := by
    intro x hx r hr
    have hadd := hq.polar_add_left x (-x) r.val
    have hzero : groupCopyPolarization L q (0 : L) r.val = 1 := by
      simp [groupCopyPolarization, hq.at_zero, hq.ne_zero r.val]
    rw [add_neg_cancel, hzero, hx r hr, one_mul] at hadd
    exact hadd.symm

/-- Once one vertical fiber survives radical cancellation, every
surviving fiber lies in one coset of the homogeneous subgroup above. -/
theorem GroupCopyQuadraticPhase.vertical_sum_ne_zero_iff_coset
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) [Fintype H]
    (base : L)
    (hbase : (∑ h : H, q (base + h.val)) ≠ 0)
    (a : L) :
    (∑ h : H, q (a + h.val)) ≠ 0 ↔
      a - base ∈ hq.verticalNoncancellationSubgroup H := by
  have hbaseCriterion := (hq.vertical_sum_ne_zero_iff H base).mp hbase
  constructor
  · intro ha r hr
    have haCriterion := (hq.vertical_sum_ne_zero_iff H a).mp ha r hr
    have hbaseEq := hbaseCriterion r hr
    have hpolarEq :
        groupCopyPolarization L q a r.val =
          groupCopyPolarization L q base r.val := by
      apply mul_left_cancel₀ (hq.ne_zero r.val)
      exact haCriterion.trans hbaseEq.symm
    have hadd := hq.polar_add_left (a - base) base r.val
    have hcoordinate : (a - base) + base = a := by abel
    rw [hcoordinate, hpolarEq] at hadd
    apply mul_right_cancel₀ (hq.polar_ne_zero base r.val)
    simpa only [one_mul] using hadd.symm
  · intro ha
    apply (hq.vertical_sum_ne_zero_iff H a).mpr
    intro r hr
    have hadd := hq.polar_add_left (a - base) base r.val
    have hcoordinate : (a - base) + base = a := by abel
    rw [hcoordinate, ha r hr, one_mul] at hadd
    rw [hadd]
    exact hbaseCriterion r hr

end SymPlGH.Core
