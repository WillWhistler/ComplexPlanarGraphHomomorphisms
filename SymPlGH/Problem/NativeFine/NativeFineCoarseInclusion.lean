module

public import SymPlGH.Problem.Native.NativeReverseEndCable

/-!
# The original coarse neutral classes inside the fine classes

Each coarse coordinate uses a uniform coefficient on its finer
class labels. The actual neutral coarse projector is the return
of the same charged diagonal split.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I J C : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ} {d : R.PortCurrent}
  (T : NativeCarryChart side R colour embed d J C)

local notation "site" => (fun _ : Fin 1 => side)
local notation "p[" x "]" => (fun _ : Fin 1 => x)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "B" => H * T.neutralChart
local notation "D" => T.neutralCoarseChart
local notation "U" => H * T.coarseChart
local notation "V" => Matrix.map U (starRingEnd ℂ)
local notation "K" => orderedProductChart V U
local notation "Δ" => coordinateCopy (C := C)

/-- The scale of the fine-to-coarse inclusion. -/
abbrev fineCoarseScale : ℂ :=
  balancedCopyScale T.fineWidth * (balancedCopyScale T.coarseWidth)⁻¹

/-- The inclusion matrix of fine into coarse classes. -/
def fineCoarseInclusion : Matrix J C ℂ :=
  Matrix.of fun j c => if T.parent j = c then T.fineCoarseScale else 0

omit [DecidableEq I] in
/-- The fine-coarse scale is nonzero. -/
theorem fineCoarseScale_ne_zero : T.fineCoarseScale ≠ 0 :=
  mul_ne_zero (balancedCopyScale_ne_zero T.fineWidth T.finePositive)
    (inv_ne_zero (balancedCopyScale_ne_zero T.coarseWidth T.coarsePositive))

omit [DecidableEq I] in
/-- The inclusion is in the real unphased coordinates of both
original physical class charts. -/
theorem neutralCoarseChart_eq_fine : D = B * T.fineCoarseInclusion := by
  change H * phasedClassChart (T.parent ∘ T.fine) T.coarseWidth (fun _ => 1) =
    (H * T.neutralChart) * T.fineCoarseInclusion
  rw [Matrix.mul_assoc]
  apply congrArg (H * ·)
  ext x c
  have coefficient :
      (T.neutralChart * T.fineCoarseInclusion) x c =
        (balancedCopyScale T.fineWidth)⁻¹ * T.fineCoarseInclusion (T.fine x) c := by
    simp only [Matrix.mul_apply, neutralChart, phasedClassChart, Matrix.of_apply, mul_one,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [coefficient]
  by_cases same : T.parent (T.fine x) = c
  · simp only [phasedClassChart, Matrix.of_apply, Function.comp_apply, same, ite_true, mul_one,
      fineCoarseInclusion, fineCoarseScale, ← mul_assoc,
      inv_mul_cancel₀ (balancedCopyScale_ne_zero _ T.finePositive), one_mul]
  · simp [phasedClassChart, fineCoarseInclusion, same]

/-- The fine-coarse inclusion is an isometry. -/
theorem fineCoarseInclusion_isometry :
    T.fineCoarseInclusionᴴ * T.fineCoarseInclusion = 1 := by
  have h := T.physicalNeutralCoarseChart_isometry
  rw [T.neutralCoarseChart_eq_fine, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (B)ᴴ, physicalChart_isometry (colour := colour) _ T.neutralChart_isometry,
    Matrix.one_mul] at h
  exact h

omit [DecidableEq I] in
/-- The fine-coarse inclusion maps the uniform vector to a scalar multiple of the uniform vector. -/
theorem fineCoarseInclusion_uniform :
    T.fineCoarseInclusion *ᵥ (fun _ : C => (1 : ℂ)) = T.fineCoarseScale • (fun _ : J => (1 : ℂ)) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, fineCoarseInclusion, Matrix.of_apply, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]

/-- The range projection of the fine-coarse inclusion fixes the all-ones vector. -/
theorem fineCoarseInclusion_fixes_uniform :
    (T.fineCoarseInclusion * T.fineCoarseInclusionᴴ) *ᵥ (fun _ : J => (1 : ℂ)) =
      (fun _ => (1 : ℂ)) := by
  let W := T.fineCoarseInclusion
  let s := T.fineCoarseScale
  have uniform : W *ᵥ (s⁻¹ • (fun _ : C => (1 : ℂ))) = (fun _ : J => (1 : ℂ)) := by
    rw [Matrix.mulVec_smul, T.fineCoarseInclusion_uniform, smul_smul, inv_mul_cancel₀ T.fineCoarseScale_ne_zero,
      one_smul]
  rw [← uniform, Matrix.mulVec_mulVec, Matrix.mul_assoc, T.fineCoarseInclusion_isometry, Matrix.mul_one]

omit [DecidableEq I] in
/-- The parent map from fine to coarse classes is surjective. -/
theorem fineCoarseParent_surjective : Function.Surjective T.parent := by
  intro c
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ((T.coarseCount c).symm ▸ T.coarsePositive)
  exact ⟨T.fine i,(Finset.mem_filter.mp hi).2⟩

variable (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (edge : ∀ x y, P.block x y ^ (mirror.period-1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (mirror.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m x, P.rightFields.get (mirror.rightLabel m) x = conj (P.rightFields.get m x))

/-- The placed neutral coarse projector. -/
def placedNeutralCoarseProjector : MarkedRectangularOperator R site site p[0] p[0] :=
  (T.placedReverseClassSplit mirror).series ((T.placedReverseClassSplit mirror).adjoint mirror)

/-- The scale of the coarse projector. -/
abbrev neutralCoarseProjectorScale : P.field.K :=
  let t := conj T.coarseScale * T.coarseScale
  (conj t * t) / (T.coarseWidth : P.field.K)

omit [DecidableEq I] in
/-- The neutral coarse projector scale is nonzero. -/
theorem neutralCoarseProjectorScale_ne_zero : T.neutralCoarseProjectorScale conj ≠ 0 := by
  have t := mul_ne_zero ((map_ne_zero conj).mpr T.coarseLive) T.coarseLive
  apply div_ne_zero (mul_ne_zero ((map_ne_zero conj).mpr t) t)
  apply (map_ne_zero embed).mp
  rw [map_natCast]
  exact Nat.cast_ne_zero.mpr T.coarsePositive.ne'

include compatible edge left right in
/-- The coarse projection has its original neutral field scale. -/
theorem placedNeutralCoarseProjector_table
    (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour) :
    (T.placedNeutralCoarseProjector mirror).table.map embed =
      embed (T.neutralCoarseProjectorScale conj) • (D * (D)ᴴ) := by
  let t := conj T.coarseScale * T.coarseScale
  let root := balancedCopyScale T.coarseWidth
  let split := T.placedReverseClassSplit mirror
  have read := table_map_series_supported split (split.adjoint mirror)
    embed D K D (root⁻¹ • Δ) (root⁻¹ • (Δ)ᴴ) t (conj t)
    (orderedProductChart_isometry V U T.dualCoarseChart_isometry T.physicalCoarseChart_isometry)
    (T.placedReverseClassSplit_table mirror conj compatible edge left right complete)
    (T.placedReverseClassCap_table mirror conj compatible edge left right complete)
  have pay : root⁻¹ * root⁻¹ = (embed (T.coarseWidth : P.field.K))⁻¹ := by
    rw [← mul_inv, show root*root = (T.coarseWidth : ℂ) from balancedCopyScale_sq _,
      map_natCast]
  rw [placedNeutralCoarseProjector, read]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pay, coordinateCopy_isometry, Matrix.mul_one]
  rw [neutralCoarseProjectorScale, map_div₀, div_eq_mul_inv]

end SymPlGH.TwoSorted.NativeCarryChart
