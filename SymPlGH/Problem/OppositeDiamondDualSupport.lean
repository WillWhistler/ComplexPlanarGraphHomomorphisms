module

public import SymPlGH.Problem.RestrictedHadamardSaturation
public import SymPlGH.Problem.OppositeDiamondSupportBound

/-!
# Support of a saturated opposite diamond

Tightness at a fixed diamond row makes its support precisely the
column pairs whose phase ratios are constant on every chord twin
fibre. The exact invertible quotient supplies the kernel comparison
on the original colour carrier.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Matrix Classical

variable {C B : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

/-- The exact support at a saturated row is the dual of the chord's
twin partition, read in the conjugate-column convention for the
quadratic form. -/
theorem oppositeDiamond_support_iff_phasesConstant_of_saturatedWidth
    (H : Matrix C C ℂ) (hadamard : H.IsHadamard)
    (S : Matrix C C ℝ) (positive : S.PosSemidef)
    (Q : Matrix B B ℝ) (invertible : IsUnit Q) (part : C → B) (onto : Function.Surjective part)
    (pullback : S = Q.submatrix part part)
    (t : ℕ) (width : ∀ b, Nat.card {a // part a = b} = t)
    (i : C) (saturated : Nat.card {j // realOppositeDiamond H S i j ≠ 0} * t = Fintype.card C)
    (j : C) :
    realOppositeDiamond H S i j ≠ 0 ↔
      ∀ a b, part a = part b → diamondColumnPhase H j i a = diamondColumnPhase H j i b := by
  let F := Finset.univ.filter fun j => realOppositeDiamond H S i j ≠ 0
  let T (label : B) := Finset.univ.filter fun a => part a = label
  have sizeT (label : B) : (T label).card = t := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, T] using width label
  have sizeF : F.card * t = Fintype.card C := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, F] using saturated
  have zero (label : B) (j : C) (outside : j ∉ F) :
      (∑ a ∈ T label, diamondColumnPhase H j i a) = 0 := by
    have vanish : realOppositeDiamond H S i j = 0 := by
      by_contra live
      exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩)
    simpa only [T, diamondColumnPhase, mul_comm] using
      restrictedColumnCorrelation_eq_zero_of_diamond_zero H S positive Q invertible part onto pullback i j vanish label
  constructor
  · intro live a b same
    exact restrictedColumnPhases_eq_of_saturatedSupport H hadamard (T (part a)) F i
      (zero (part a)) (by rw [sizeT, sizeF])
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩)
      a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
      b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same.symm⟩)
  · intro constant vanish
    have outside : j ∉ F := fun h => (Finset.mem_filter.mp h).2 vanish
    let T₀ := T (part i)
    have i_in : i ∈ T₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
    have count_nz : (T₀.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i,i_in⟩).ne'
    have phase_nz : diamondColumnPhase H j i i ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_diamondColumnPhase H hadamard]; exact one_ne_zero)
    have value : ∑ a ∈ T₀, diamondColumnPhase H j i a = (T₀.card : ℂ) * diamondColumnPhase H j i i := by
      rw [Finset.sum_congr rfl (fun a ha => constant a i (Finset.mem_filter.mp ha).2)]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rfl
    exact (mul_ne_zero count_nz phase_nz) (value ▸ zero (part i) j outside)

end SymPlGH.TwoSorted
