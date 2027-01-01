module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticFiberPhase

/-!
# Quadratic closure of a vertical partial sum

The partial sum of a normalized quadratic phase over a finite subgroup
is either zero or a quadratic phase on a single affine coset of the
ambient group. Its support and scalar are exact, including zero Gauss
sums and degenerate vertical polarizations.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {q : L → ℂ}

/-- Normalizing at a base point commutes with a vertical partial sum,
with the original phase value kept as an exact scalar. -/
theorem GroupCopyQuadraticPhase.vertical_sum_shift
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) [Fintype H]
    (base x : L) :
    (∑ h : H, q ((base + x) + h.val)) =
      q base *
        ∑ h : H, groupCopyShiftPhase q base (x + h.val) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  unfold groupCopyShiftPhase
  rw [← add_assoc]
  field_simp [hq.ne_zero base]

/-- Summing a normalized quadratic phase over a finite subgroup
preserves the zero-or-quadratic-coset semantic class. -/
theorem GroupCopyQuadraticPhase.vertical_sum_easy
    (hq : GroupCopyQuadraticPhase L q)
    (H : AddSubgroup L) [Fintype H] :
    GroupCopyEasyMark (fun x : L => ∑ h : H, q (x + h.val)) := by
  classical
  by_cases hex : ∃ base : L,
      (∑ h : H, q (base + h.val)) ≠ 0
  · obtain ⟨base, hbase⟩ := hex
    let q₀ : L → ℂ := groupCopyShiftPhase q base
    let hq₀ : GroupCopyQuadraticPhase L q₀ := hq.shift base
    have hgauss : (∑ h : H, q₀ h.val) ≠ 0 := by
      have h := hq.vertical_sum_eq_gauss H base
      change (∑ h : H, q (base + h.val)) =
        q base * ∑ h : H, q₀ h.val at h
      rw [h] at hbase
      exact (mul_ne_zero_iff.mp hbase).2
    have htrivial :=
      (hq₀.restrict H).sum_ne_zero_iff_radical_phase_one.mp hgauss
    obtain ⟨qbar, hbar, hdesc, hzero⟩ :=
      (hq₀.restrict H).exists_nondegenerate_quotient htrivial
    let K : AddSubgroup L := hq₀.verticalNoncancellationSubgroup H
    let phase : K → ℂ := fun x =>
      q₀ x.val /
        qbar (hq₀.verticalPolarTransport H qbar hbar hzero x)
    right
    refine ⟨{
      subgroup := K
      shift := base
      scalar := ∑ h : H, q (base + h.val)
      scalar_ne_zero := hbase
      phase := phase
      phase_quadratic := ?_
      on_coset := ?_
      outside_coset := ?_
    }⟩
    · exact hq₀.vertical_sum_ratio_quadratic H qbar hbar hzero
    · intro x
      have hsum := hq₀.vertical_sum_phase_formula
        H qbar hbar hdesc hzero x
      have hshift := hq.vertical_sum_shift H base x.val
      have hscalar := hq.vertical_sum_eq_gauss H base
      change (∑ h : H, q (base + h.val)) =
        q base * ∑ h : H, q₀ h.val at hscalar
      change (∑ h : H, q ((base + x.val) + h.val)) =
        (∑ h : H, q (base + h.val)) * phase x
      rw [hshift, hsum, hscalar]
      ring
    · intro a ha
      have hzeroSum :
          (∑ h : H, q₀ ((a - base) + h.val)) = 0 := by
        by_contra hnonzero
        have hs := (hq₀.vertical_sum_ne_zero_iff_coset
          H 0 (by simpa using hgauss) (a - base)).mp hnonzero
        apply ha
        simpa only [sub_zero] using hs
      have hcoord : base + (a - base) = a := by abel
      have hshift := hq.vertical_sum_shift H base (a - base)
      rw [hcoord] at hshift
      rw [hshift, hzeroSum, mul_zero]
  · left
    funext x
    by_contra hx
    exact hex ⟨x, hx⟩

end SymPlGH.Core
