module

public import SymPlGH.Problem.NativeField.NativeFieldRatioWitness
public import SymPlGH.Problem.Field.FieldRangeCopiedColumn
public import SymPlGH.Core.Checkerboard.CheckerboardFieldCubePairing

/-!
# Verification vectors on the original field chart

Every left output admits an occupied ratio of the original field.
The read of a right basis colour is the copied class column, with
its original phase and the width of that class.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition Matrix
open scoped Matrix Classical

variable {q period : ℕ} {P : Presentation q q}
  (conj : P.field.K →+* P.field.K) (mark : Fin P.rightFields.length) (a b : Fin period)

local notation "embed" => P.field.complexEmbedding
local notation "A" => leftPowerSourceMatrix embed a.val
local notation "B" => leftPowerSourceMatrix embed b.val
local notation "rows" => mixedRows conj mark a b
local notation "f" => (embed ∘ P.rightFields.get mark)
local notation "T" => fieldCurrentMiddle A B f

/-- Each original output colour has a retained ratio in the
field chart. The adjoint field reader has a nonzero row sum
at any original colour on its support. -/
theorem exists_fieldClassInclusion_retainedRatio_at_output {mass : ℕ}
    (chart : FieldReaderClassChart conj rows mass) [Fintype (FieldReaderClass rows)]
    (compatible : ∀ z, embed (conj z) = star (embed z)) (order : 0 < q)
    (hA : (A).IsHadamard) (hB : (B).IsHadamard) (live : ∃ y, P.rightFields.get mark y ≠ 0)
    (z : Fin q) :
    let J := fieldClassInclusion chart embed
    ∃ x, (J * Jᴴ) *ᵥ poweredLeftRatio A B x z = poweredLeftRatio A B x z := by
  intro J
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  have occupied : ∃ x : Fin q, (T) x z ≠ 0 := by
    by_contra! absent
    obtain ⟨y,hy⟩ := live
    have adjoint := fieldCurrent_rowSum B A (fun k => star (f k)) hA hB y z
    rw [← fieldCurrent_conjTranspose A B f y] at adjoint
    have zero (x : Fin q) : ((fieldCurrent (starRingEnd ℂ) A B f y)ᴴ) z x = 0 := by
      rw [Matrix.conjTranspose_apply,fieldCurrent_apply,absent x,mul_zero,zero_mul,star_zero]
    simp only [zero,Finset.sum_const_zero] at adjoint
    exact (star_ne_zero.mpr ((map_ne_zero embed).mpr hy)) adjoint.symm
  obtain ⟨x,hx⟩ := occupied
  exact ⟨x,fieldClassInclusion_keepsMixedRatio embed conj mark a b chart compatible x z hx⟩

variable {mass : ℕ} {V : Fin q → Fin q × Fin q → P.field.K}

/-- The verification vector at the original right colour has the
phase of the corresponding physical row of the occupied chart. -/
theorem poweredRightVerification_fieldClass (chart : FieldReaderClassChart conj V mass)
    (k : Fin q) :
    let J := fieldClassInclusion chart embed
    let width : ℂ := (Real.sqrt (chart.width : ℝ) : ℂ)
    let phase := embed (fieldReaderPhase conj V mass k)
    poweredRightVerification J k = fun i => if i = fieldReaderClass V k then star (width⁻¹ * phase) else 0 := by
  intro J width phase
  let _ : DecidableEq (Fin q) := fun a b => Classical.propDecidable (a = b)
  rw [poweredRightVerification,Matrix.mulVec_single_one]
  funext i
  change star (if fieldReaderClass V k = i then width⁻¹ * phase else 0) = _
  by_cases same : i = fieldReaderClass V k
  · rw [ite_eq_left same,ite_eq_left same.symm]
  · rw [ite_eq_right same,ite_eq_right (Ne.symm same),star_zero]

end SymPlGH.TwoSorted.FieldReaderCycle
