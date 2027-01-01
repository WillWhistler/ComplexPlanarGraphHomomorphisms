module

public import SymPlGH.Core.PoweredSourceCubeRangeOverlap
public import SymPlGH.Problem.EvenChargeFieldClasses
public import SymPlGH.Problem.Native.NativeLeftChargedCycle
public import SymPlGH.Problem.Field.FieldClassInclusion

/-!
# A retained ratio in the original field chart

A nonzero middle entry makes its left ratio a vector in the
occupied field classes. This is the positive reference entry
for the physical mixed diamond.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition Matrix
open scoped Matrix Classical

variable {q period : ℕ} {P : Presentation q q}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (mark : Fin P.rightFields.length) (a b : Fin period)

local notation "A" => leftPowerSourceMatrix embed a.val
local notation "B" => leftPowerSourceMatrix embed b.val
local notation "content" => mixedRows conj mark a b
local notation "f" => (embed ∘ P.rightFields.get mark)
local notation "middle" => fieldCurrentMiddle A B f

private theorem mixed_row_as_ratio (compatible : ∀ z, embed (conj z) = star (embed z))
    (x z y : Fin q) : embed (content y (x,z)) = poweredLeftRatio A B x z y * middle x z := by
  unfold mixedRows
  rw [fieldCurrent_embed embed conj compatible]
  change fieldCurrent (starRingEnd ℂ) A B f y x z = _
  rw [fieldCurrent_apply]
  dsimp only [poweredLeftRatio]
  ring

/-- A nonzero slice uses the same phase on every one of its colours
as the original field chart. Hence its whole ratio is occupied. -/
theorem fieldClassInclusion_keepsMixedRatio {mass : ℕ}
    (C : FieldReaderClassChart conj content mass) [Fintype (FieldReaderClass content)]
    (compatible : ∀ z, embed (conj z) = star (embed z)) (x z : Fin q) (live : middle x z ≠ 0) :
    let J := fieldClassInclusion C embed
    let v := poweredLeftRatio A B x z
    (J * Jᴴ) *ᵥ v = v := by
  intro J v
  let idx := fieldReaderClass content
  let rep := fieldReaderRepresentative content
  let phase y := embed (fieldReaderPhase conj content mass y)
  let root : ℂ := ↑(Real.sqrt (C.width : ℝ))
  have rootLive : root ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr C.width_pos)).ne'
  have phaseOnRatio (y : Fin q) : v y = phase y * v (rep (idx y)) := by
    have coeff := congrArg embed (C.row y (x,z))
    rw [map_mul, mixed_row_as_ratio embed conj mark a b compatible,
      mixed_row_as_ratio embed conj mark a b compatible] at coeff
    apply mul_right_cancel₀ live
    rw [← mul_assoc] at coeff
    exact coeff
  let w (i : FieldReaderClass content) := root * v (rep i)
  have read : J *ᵥ w = v := by
    funext y
    simp only [J,fieldClassInclusion,classDecoder,Matrix.mulVec,dotProduct]
    change (∑ i, (if idx y = i then root⁻¹ * phase y else 0) * w i) = v y
    rw [Finset.sum_eq_single (idx y)]
    · simp only [ite_true,w]
      rw [phaseOnRatio y, show (root⁻¹ * phase y) * (root * v (rep (idx y))) =
          (root⁻¹ * root) * (phase y * v (rep (idx y))) by ring,
        inv_mul_cancel₀ rootLive,one_mul]
    · intro j _ off
      rw [ite_eq_right (Ne.symm off),zero_mul]
    · simp
  rw [← read, Matrix.mulVec_mulVec, Matrix.mul_assoc, fieldClassInclusion_isometry C embed compatible,
    Matrix.mul_one]

/-- A nonzero original folded field supplies a retained ratio for
calibrating the same physical charged field projection. -/
theorem exists_fieldClassInclusion_retainedRatio {mass : ℕ}
    (C : FieldReaderClassChart conj content mass) [Fintype (FieldReaderClass content)]
    (compatible : ∀ z, embed (conj z) = star (embed z)) (order : 0 < q)
    (hadA : (A).IsHadamard) (hadB : (B).IsHadamard) (live : ∃ y, P.rightFields.get mark y ≠ 0) :
    let J := fieldClassInclusion C embed
    ∃ x z, (J * Jᴴ) *ᵥ poweredLeftRatio A B x z = poweredLeftRatio A B x z := by
  intro J
  have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr order.ne'
  have mLive : middle ≠ 0 := by
    intro zero
    have restore : Aᴴ * middle * B = (q : ℂ) • Matrix.diagonal f := by
      unfold fieldCurrentMiddle
      simp only [Fintype.card_fin, Matrix.mul_smul, Matrix.smul_mul]
      have rebracket : Aᴴ * (A * Matrix.diagonal f * Bᴴ) * B =
          (Aᴴ * A) * Matrix.diagonal f * (Bᴴ * B) := by simp only [Matrix.mul_assoc]
      rw [rebracket, hadA.conjTranspose_mul, hadB.conjTranspose_mul]
      simp only [Fintype.card_fin, Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,one_mul]
      rw [← mul_assoc,inv_mul_cancel₀ qLive,one_mul]
    obtain ⟨y,nonzero⟩ := live
    have coeff := congrArg (fun T : Matrix (Fin q) (Fin q) ℂ => T y y) restore
    simp only [zero,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.diagonal_apply_eq] at coeff
    exact ((map_ne_zero embed).mpr nonzero) ((mul_eq_zero.mp coeff.symm).resolve_left qLive)
  have present : ∃ x z, middle x z ≠ 0 := by
    by_contra! all
    apply mLive
    ext x z
    exact all x z
  obtain ⟨x,z,nonzero⟩ := present
  exact ⟨x,z,fieldClassInclusion_keepsMixedRatio embed conj mark a b C compatible x z nonzero⟩

end SymPlGH.TwoSorted.FieldReaderCycle
