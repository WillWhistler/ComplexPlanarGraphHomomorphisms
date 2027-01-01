module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticPolarDual
public import SymPlGH.Core.Finite.FiniteGroupCopyCharacterDescent

/-!
# Nondegenerate complex phase on the radical quotient

When the radical character of a finite quadratic phase is trivial,
its exact phase descends to a nondegenerate quadratic phase on the
quotient. The complex-valued version keeps the scalar used by the
group-copy evaluator.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {q : L → ℂ}

/-- A finite quadratic phase with trivial radical character has an
exact nondegenerate complex phase on its radical quotient. -/
theorem GroupCopyQuadraticPhase.exists_nondegenerate_quotient
    [Fintype L]
    (hq : GroupCopyQuadraticPhase L q)
    (htrivial : ∀ r ∈ hq.radical, q r = 1) :
    ∃ qbar : L ⧸ hq.radical → ℂ,
      ∃ hbar : GroupCopyQuadraticPhase
          (⊤ : AddSubgroup (L ⧸ hq.radical))
          (fun x => qbar x.val),
        (∀ x : L, qbar (QuotientAddGroup.mk' hq.radical x) = q x) ∧
        hbar.radical = ⊥ := by
  obtain ⟨qbarCircle, hdesc, _⟩ :=
    hq.sum_eq_radical_card_mul_quotient htrivial
  have hquad := groupQuotient_phase_quadratic
    hq.radical (groupCopyCirclePhase hq.norm_one)
    hq.circle_at_zero hq.circle_polar_left
    hq.circle_polar_right qbarCircle hdesc
  obtain ⟨hzero, hleft, hright⟩ := hquad
  have hrad := groupQuadraticRadical_quotient_eq_bot
    (groupCopyCirclePhase hq.norm_one)
    hq.circle_at_zero hq.circle_polar_left
    qbarCircle hdesc hzero hleft
  let qbar : L ⧸ hq.radical → ℂ := fun x => (qbarCircle x : ℂ)
  have hphase : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup (L ⧸ hq.radical))
      (fun x => qbar x.val) := by
    constructor
    · exact congrArg (fun c : Circle => (c : ℂ)) hzero
    · intro x
      simpa [qbar] using Circle.norm_coe (qbarCircle x.val)
    · intro x y z
      have h := hleft x.val y.val z.val
      apply congrArg (fun c : Circle => (c : ℂ)) at h
      simpa [groupCopyPolarization, groupPolar, qbar] using h
    · intro x y z
      have h := hright x.val y.val z.val
      apply congrArg (fun c : Circle => (c : ℂ)) at h
      simpa [groupCopyPolarization, groupPolar, qbar] using h
  refine ⟨qbar, hphase, ?_, ?_⟩
  · intro x
    exact congrArg (fun c : Circle => (c : ℂ)) (hdesc x)
  · have hpolar (x y : L ⧸ hq.radical) :
        groupCopyPolarization
          (⊤ : AddSubgroup (L ⧸ hq.radical))
          (fun z => qbar z.val)
          (⟨x, AddSubgroup.mem_top x⟩ :
            (⊤ : AddSubgroup (L ⧸ hq.radical)))
          (⟨y, AddSubgroup.mem_top y⟩ :
            (⊤ : AddSubgroup (L ⧸ hq.radical))) =
          ((groupPolar qbarCircle x y : Circle) : ℂ) := by
      simp [groupCopyPolarization, groupPolar, qbar]
    ext x
    rw [hphase.mem_radical_iff_polar]
    constructor
    · intro hx
      have hxrad : x.val ∈
          groupQuadraticRadical qbarCircle hzero hleft := by
        rw [mem_groupQuadraticRadical_iff]
        intro y
        apply Circle.coe_injective
        simpa only [hpolar, Circle.coe_one] using
          hx (⟨y, AddSubgroup.mem_top y⟩ :
            (⊤ : AddSubgroup (L ⧸ hq.radical)))
      have hxzero : x.val = 0 := by
        change groupQuadraticRadical qbarCircle hzero hleft = ⊥ at hrad
        simpa only [hrad, AddSubgroup.mem_bot] using hxrad
      exact Subtype.ext hxzero
    · intro hx y
      have hval : x.val = 0 := by simpa using hx
      have hxrad : x.val ∈
          groupQuadraticRadical qbarCircle hzero hleft := by
        rw [hval]
        exact zero_mem _
      have h := (mem_groupQuadraticRadical_iff
        qbarCircle hzero hleft x.val).mp hxrad y.val
      have hcoe := congrArg (fun c : Circle => (c : ℂ)) h
      simpa only [hpolar, Circle.coe_one] using hcoe

end SymPlGH.Core
