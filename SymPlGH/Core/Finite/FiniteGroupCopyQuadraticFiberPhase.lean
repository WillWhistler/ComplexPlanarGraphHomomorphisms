module

public import SymPlGH.Core.Finite.FiniteGroupCopyVerticalPolarTransport
public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticGaussShift

/-!
# Exact quadratic phase of a surviving partial sum

The polar character of a surviving horizontal displacement is represented
by one element of the nondegenerate quotient of the vertical group. This
identifies the partial sum, including its complex scalar, with a quotient
of two normalized quadratic phases.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {q : L → ℂ}

/-- A surviving horizontal displacement has the exact phase ratio of
its value and the transported quotient value. -/
theorem GroupCopyQuadraticPhase.vertical_sum_phase_formula
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) [Fintype H]
    (qbar : H ⧸ (hq.restrict H).radical → ℂ)
    (hbar : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical))
      (fun z => qbar z.val))
    (hdesc : ∀ h : H,
      qbar (QuotientAddGroup.mk' (hq.restrict H).radical h) = q h.val)
    (hzero : hbar.radical = ⊥)
    (x : hq.verticalNoncancellationSubgroup H) :
    (∑ h : H, q (x.val + h.val)) =
      (∑ h : H, q h.val) *
        (q x.val /
          qbar (hq.verticalPolarTransport H qbar hbar hzero x)) := by
  classical
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk'_surjective
    (hq.restrict H).radical
    (hq.verticalPolarTransport H qbar hbar hzero x)
  have hpolar (h : H) :
      groupCopyPolarization L q x.val h.val =
        groupCopyPolarization H (fun z => q z.val) t h := by
    have hs := hq.verticalPolarTransport_spec H qbar hbar hzero x h
    rw [← ht] at hs
    simpa only [groupCopyPolarization, AddSubgroup.coe_add,
      ← map_add, hdesc] using hs.symm
  have hsum :
      (∑ h : H, q (x.val + h.val)) =
        q x.val *
          ∑ h : H, q h.val * groupCopyPolarization H
            (fun z => q z.val) t h := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [← hpolar]
    unfold groupCopyPolarization
    field_simp [hq.ne_zero x.val, hq.ne_zero h.val]
  rw [hsum, (hq.restrict H).sum_mul_polar t]
  rw [← hdesc t, ht]
  ring

/-- The exact ratio supplied by the vertical polar transport is a
normalized quadratic phase on the surviving subgroup. -/
theorem GroupCopyQuadraticPhase.vertical_sum_ratio_quadratic
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) [Fintype H]
    (qbar : H ⧸ (hq.restrict H).radical → ℂ)
    (hbar : GroupCopyQuadraticPhase
      (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical))
      (fun z => qbar z.val))
    (hzero : hbar.radical = ⊥) :
    GroupCopyQuadraticPhase (hq.verticalNoncancellationSubgroup H)
      (fun x => q x.val /
        qbar (hq.verticalPolarTransport H qbar hbar hzero x)) := by
  let T := hq.verticalPolarTransport H qbar hbar hzero
  let TTop : hq.verticalNoncancellationSubgroup H →+
      (⊤ : AddSubgroup (H ⧸ (hq.restrict H).radical)) := {
    toFun := fun x => ⟨T x, AddSubgroup.mem_top _⟩
    map_zero' := Subtype.ext T.map_zero
    map_add' := fun x y => Subtype.ext (T.map_add x y)
  }
  simpa [TTop, T] using
    (hq.comp (hq.verticalNoncancellationSubgroup H).subtype).div
      (hbar.comp TTop)

end SymPlGH.Core
