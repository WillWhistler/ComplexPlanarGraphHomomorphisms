module

public import SymPlGH.Core.Matrix.MatrixClassProjection
public import SymPlGH.Problem.Native.NativeLeftPowerGram
public import SymPlGH.Problem.Native.NativeNeutralDiamondCaps
public import SymPlGH.Problem.Native.NativeNeutralReturnPositivePowers
public import SymPlGH.Problem.PoweredColumnNativeCoupon
public import SymPlGH.Problem.Public.PublicGramCharts

/-!
# The physical diamond of the powered row partition

The neutral chord reads the indicator of the original powered
row classes with the exact field payment. The opposite diamond
tests the unpowered column ratios by class averaging.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open SymPlGH.Core

/-- Both finite counts enumerate the same field class. -/
theorem fieldReaderClassSize_card {C I K : Type*} [Fintype C] [Field K]
    (V : C → I → K) (i : C) :
    (matrixAverageClass (Setoid.ker (fieldReaderClass V)) i).card = fieldReaderClassSize V i := by
  classical
  unfold fieldReaderClassSize
  congr 1
  ext j
  simp only [mem_matrixAverageClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact eq_comm

end SymPlGH.Envelope

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Core SymPlGH.Envelope
open scoped Matrix BigOperators Classical ComplexOrder

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {power period : ℕ} {conj : P.field.K →+* P.field.K}
  (chart : FieldReaderClassChart conj (leftPowerRows P power) q)

local notation "read" => P.field.complexEmbedding
local notation "Base" => Presentation.complexMatrix P
local notation "V" => leftPowerRows P power
local notation "classes" => Setoid.ker (fieldReaderClass V)

include chart in
/-- The actual neutral chord for the powered row classes uses only
the original edges and has integer payment `q ^ 2`. -/
theorem poweredLeftCoarseChord_table
    (positive : 0 < period)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (compatible : ∀ z, read (conj z) = star (read z))
    (torsion : ∀ i j, P.block i j ^ period = 1)
    (x y : Fin q) :
    (poweredColumnNativeCoupon P R power period positive leftPeriod rightPeriod).table x y =
      if fieldReaderClass V x = fieldReaderClass V y then (q : P.field.K)^2 else 0 := by
  let phase (x : Fin q) := read (fieldReaderPhase conj V q x)
  have unit (x : Fin q) : phase x ∈ unitary ℂ := by
    apply Unitary.mem_iff_self_mul_star.mpr
    simpa only [phase, map_mul, compatible, map_one] using congrArg read (chart.unit x)
  have proportional (a b : Fin q) (same : fieldReaderClass V a = fieldReaderClass V b) :
      ∃ u ∈ unitary ℂ, ∀ j, Baseᵀ j b ^ power = u * Baseᵀ j a ^ power := by
    refine ⟨phase b * star (phase a), mul_mem (unit b) (Unitary.star_mem (unit a)), ?_⟩
    intro j
    have ar := congrArg read (chart.row a j)
    have br := congrArg read (chart.row b j)
    simp only [map_mul] at ar br
    rw [← same] at br
    change read (P.block b j) ^ power = (phase b * star (phase a)) * read (P.block a j) ^ power
    rw [← map_pow, ← map_pow]
    change read (V b j) = (phase b * star (phase a)) * read (V a j)
    rw [ar, br]
    change phase b * _ = (phase b * star (phase a)) * (phase a * _)
    rw [mul_assoc, ← mul_assoc (star (phase a)), Unitary.star_mul_self_of_mem (unit a), one_mul]
  have orthogonal (a b : Fin q) (different : fieldReaderClass V a ≠ fieldReaderClass V b) :
      poweredColumnPairing Baseᵀ power a b = 0 := by
    have zero := chart.gram b a
    rw [ite_eq_right (Ne.symm different)] at zero
    have image := congrArg read zero
    rw [map_zero, fieldReaderGram_embed read conj compatible] at image
    simpa only [poweredColumnPairing, Matrix.transpose_apply, Presentation.complexMatrix, ← map_pow, leftPowerRows,
        mul_comm] using image
  have exactRead := poweredColumnNativeCoupon_table P R power period positive leftPeriod rightPeriod Baseᵀ
    (fun _ _ => rfl) (fun j i => by
      change read (P.block i j) ^ period = 1
      rw [← map_pow, torsion, map_one]) (fieldReaderClass V) proportional orthogonal x y
  by_cases same : fieldReaderClass V x = fieldReaderClass V y <;> simpa only [same, ite_true, ite_false] using exactRead

/-- The unpowered column ratio on the original left colour set. -/
def originalColumnRatio (H : Matrix (Fin q) (Fin q) ℂ) (w l : Fin q) : Fin q → ℂ :=
  fun i => star (H i l) * H i w

/-- At finite raw type on the physical opposite cut, each unpowered
column ratio is constant on every coarse row class or has zero sum
on every such class. Both alternatives follow from the same
original neutral diamond with diagonal payment `q ^ 3 * width`. -/
theorem originalColumnRatio_classAlternatives
    (positive : 0 < period) (qPositive : 0 < q)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (compatible : ∀ z, read (conj z) = star (read z))
    (torsion : ∀ i j, P.block i j ^ period = 1)
    (hadamard : Matrix.IsHadamard Base)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => true)).Finite)
    (w l : Fin q) :
    let chord := poweredColumnNativeCoupon P R power period positive leftPeriod rightPeriod
    let diamond := chord.oppositeDiamond period positive leftPeriod rightPeriod
    let paid := (q : P.field.K)^3 * (chart.width : P.field.K)
    let v := originalColumnRatio Base w l
    diamond.table l l = paid ∧ (diamond.table l w = 0 ∨ diamond.table l w = paid) ∧
      ((∀ i j, (classes).r i j → v i = v j) ∨
        (∀ i, ∑ j ∈ matrixAverageClass classes i, v j = 0)) := by
  intro chord diamond paid v
  let scale := (q : ℝ)^2 * (chart.width : ℝ)
  let S := scale • matrixClassAverage classes
  let M := (matrixClassAverage classes).map Complex.ofRealHom
  have scalePositive : 0 < scale := mul_pos (pow_pos (Nat.cast_pos.mpr qPositive) _)
    (Nat.cast_pos.mpr chart.width_pos)
  have psd : S.PosSemidef := (matrixClassAverage_posSemidef classes).smul scalePositive.le
  let table := realOppositeDiamond Base S
  have chordRead (a b : Fin q) : read (chord.table a b) = (S a b : ℂ) := by
    rw [poweredLeftCoarseChord_table chart positive leftPeriod rightPeriod compatible torsion]
    have classSize := (fieldReaderClassSize_card V a).trans (chart.size a)
    have widthLive : (chart.width : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr chart.width_pos.ne'
    by_cases same : fieldReaderClass V a = fieldReaderClass V b
    · have related : (classes).r a b := same
      rw [ite_eq_left same, map_pow, map_natCast]
      rw [show S a b = scale * matrixClassAverage classes a b from rfl]
      simp only [matrixClassAverage, ite_eq_left related, classSize]
      change (q : ℂ)^2 = Complex.ofReal (scale * (chart.width : ℝ)⁻¹)
      rw [show scale * (chart.width : ℝ)⁻¹ = (q : ℝ)^2 by
        rw [show scale = (q : ℝ)^2 * (chart.width : ℝ) from rfl, mul_assoc,
          mul_inv_cancel₀ widthLive, mul_one]]
      rw [Complex.ofReal_pow, Complex.ofReal_natCast]
    · have unrelated : ¬ (classes).r a b := same
      rw [show S a b = scale * matrixClassAverage classes a b from rfl]
      simp only [ite_eq_right same, map_zero, matrixClassAverage, ite_eq_right unrelated, mul_zero,
        Complex.ofReal_zero]
  have readDiamond : ∀ a b, read (diamond.table a b) = (table a b : ℂ) :=
    chord.oppositeDiamond_table_represents period positive leftPeriod rightPeriod Base hadamard
      S psd (fun _ _ => rfl) chordRead
      (fun i j => by change read (P.block i j) ^ period = 1; rw [← map_pow, torsion, map_one])
  have mapped : S.map Complex.ofRealHom = (scale : ℂ) • M := by
    ext a b
    simp [S, M, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  have value (j k : Fin q) :
      (table j k : ℂ) = (scale : ℂ) *
        (star (originalColumnRatio Base k j) ⬝ᵥ (M *ᵥ originalColumnRatio Base k j)) := by
    have real : (table j k : ℂ) = oppositeDiamond Base S j k :=
      (Complex.eq_re_of_ofReal_le (r := 0) (by
        rw [Complex.ofReal_zero]
        exact oppositeDiamond_entry_nonnegative Base S psd j k)).symm
    rw [real, oppositeDiamond_eq_dotProduct_mulVec Base S j k,
      mapped, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rfl
  have diagonal (j : Fin q) : table j j = scale * (q : ℝ) := by
    have ratioOne : originalColumnRatio Base j j = 1 :=
      funext fun i => Unitary.star_mul_self_of_mem (hadamard.apply_mem i j)
    have fixed : M *ᵥ (1 : Fin q → ℂ) = 1 :=
      (matrixClassAverage_map_mulVec_eq_self_iff (K := ℂ) classes _).mpr (fun _ _ _ => rfl)
    apply Complex.ofReal_injective
    rw [value, ratioOne, fixed]
    simp [dotProduct]
  have diagPositive : 0 < table l l := by
    rw [diagonal]
    exact mul_pos scalePositive (Nat.cast_pos.mpr qPositive)
  have pay (i j : Fin q) (amount : table i j = scale * (q : ℝ)) :
      diamond.table i j = paid := by
    apply P.field.complexEmbedding.injective
    rw [readDiamond, amount]
    simp only [paid, scale, map_mul, map_pow, map_natCast,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  refine ⟨pay l l (diagonal l), ?_⟩
  rcases diamond.nonnegative_table_eq_zero_or_of_finite_parallelPowers finite table readDiamond
    (realOppositeDiamond_nonnegative Base S psd) l w l l diagPositive with zero | full
  · have fieldZero : diamond.table l w = 0 := by
      apply P.field.complexEmbedding.injective
      simp only [readDiamond, zero, Complex.ofReal_zero, map_zero]
    refine ⟨Or.inl fieldZero, Or.inr ?_⟩
    have kernel := (realOppositeDiamond_eq_zero_iff_mulVec Base S psd l w).mp zero
    rw [mapped, Matrix.smul_mulVec] at kernel
    have vanish : M *ᵥ v = 0 := (smul_eq_zero.mp kernel).resolve_left
      (Complex.ofReal_ne_zero.mpr scalePositive.ne')
    exact (matrixClassAverage_map_mulVec_eq_zero_iff classes v).mp vanish
  · refine ⟨Or.inr (pay l w (full.trans (diagonal l))), Or.inl ?_⟩
    have norm : star v ⬝ᵥ v = (q : ℂ) := by
      simp only [dotProduct, Pi.star_apply]
      have unit (i : Fin q) : v i ∈ unitary ℂ :=
        mul_mem (Unitary.star_mem (hadamard.apply_mem i l)) (hadamard.apply_mem i w)
      simp only [Unitary.star_mul_self_of_mem (unit _), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_one]
    have amount := congrArg Complex.ofReal full
    have vValue := value l w
    change (table l w : ℂ) = (scale : ℂ) * (star v ⬝ᵥ (M *ᵥ v)) at vValue
    rw [vValue, diagonal] at amount
    have scaledAmount : (scale : ℂ) * (star v ⬝ᵥ (M *ᵥ v)) = (scale : ℂ) * (q : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast] using amount
    have entire := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr scalePositive.ne') scaledAmount
    exact (matrixClassAverage_map_mulVec_eq_self_iff (K := ℂ) classes v).mp
      (classProjection_mulVec_eq_self_of_quadratic classes v (entire.trans norm.symm))

end SymPlGH.TwoSorted.FieldReaderCycle
