module

public import SymPlGH.Core.CalibratedRectangularCompression
public import SymPlGH.Core.SquareBundlePassage
public import SymPlGH.Problem.Native.NativePoweredRangePair
public import SymPlGH.Problem.NativeRight.NativeRightPowerLeftPassage
public import SymPlGH.Problem.NativeRight.NativeRightPowerRightPassage
public import SymPlGH.Problem.Native.NativeLeftPowerOwnPassage

/-!
# The square bundle between independently numbered ranges

The separate left and right physical returns determine their Gram
projections. The original square bundle gives a unitary between the
occupied coordinates and compares the two independently read passages.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.Core
open scoped Matrix Classical Kronecker

variable {q period : ℕ} {P : Presentation q q}
  (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)

local notation "LRows" => leftPowerRows P 2
local notation "RRows" => rightPowerConjugateRows (P := P) conj 2
local notation "Left" => FieldReaderClass LRows
local notation "Right" => FieldReaderClass RRows

variable (rowChart : FieldReaderClassChart conj (leftPowerRows P 2) q)
  (columnChart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj 2) q)
  [Fintype (FieldReaderClass (leftPowerRows P 2))]
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj 2))]

local notation "D" => leftPowerSourceMatrix embed 2
local notation "J" => fieldClassInclusion columnChart embed
local notation "K" => fieldClassInclusion rowChart embed

/-- The real normalization determined by the original square return. -/
def nativeSquareRoot (q width : ℕ) : ℂ := (Real.sqrt ((q * width : ℕ) : ℝ) : ℂ)

local notation "s" => nativeSquareRoot q columnChart.width

/-- The literal normalized square bundle in the two occupied charts. -/
def nativeSquareComparison : Matrix Left Right ℂ := s⁻¹ • (Kᴴ * D * J)

local notation "B" => nativeSquareComparison embed conj rowChart columnChart

/-- The two Gram calibrations on the separately constructed classes. -/
structure NativeSquareComparisonFrame where
  widths : rowChart.width = columnChart.width
  iso : Bᴴ * B = 1
  coiso : B * Bᴴ = 1
  bundle : D = s • (K * B * Jᴴ)

omit [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj 2))] in
private theorem left_square_gram (compatible : ∀ z, embed (conj z) = star (embed z)) :
    D * Dᴴ = ((q : ℂ) * (rowChart.width : ℂ)) • (K * Kᴴ) := by
  calc
    _ = (fieldReaderGramMatrix conj (leftPowerRows P 2)).map embed := by
      ext x y
      rw [Matrix.mul_apply]
      change (∑ z : Fin q, embed (leftPowerRows P 2 x z) * star (embed (leftPowerRows P 2 y z))) =
        embed (fieldReaderGram conj (leftPowerRows P 2) x y)
      rw [fieldReaderGram_embed embed conj compatible]
    _ = _ := fieldReaderGram_eq_classInclusion_projector rowChart embed compatible

/-- The two actual Grams give the calibration without coordinating
representatives of their two independently chosen class charts. -/
theorem native_square_comparison_frame (positive : 0 < q)
    (compatible : ∀ z, embed (conj z) = star (embed z)) :
    NativeSquareComparisonFrame embed conj rowChart columnChart := by
  let _ : Nonempty Right := ⟨fieldReaderClass RRows ⟨0,positive⟩⟩
  have left := left_square_gram embed conj rowChart compatible
  have right := rightPowerSourceMatrix_gram embed conj columnChart compatible
  rw [← Nat.cast_mul] at left right
  obtain ⟨size,iso,coiso,bundle⟩ := calibrated_rectangular_compression D K J
    (fieldClassInclusion_isometry rowChart embed compatible) (fieldClassInclusion_isometry columnChart embed compatible)
    (q * rowChart.width) (q * columnChart.width) (Nat.mul_pos positive columnChart.width_pos) left right
  exact ⟨Nat.eq_of_mul_eq_mul_left positive size,iso,coiso,bundle⟩

/-- The native square root is self-conjugate. -/
@[simp]
theorem nativeSquareRoot_star (q width : ℕ) : star (nativeSquareRoot q width) = nativeSquareRoot q width :=
  Complex.conj_ofReal _

/-- The square of the native square root is `q` times the width. -/
theorem nativeSquareRoot_sq (q width : ℕ) : nativeSquareRoot q width * nativeSquareRoot q width = (q : ℂ) * width := by
  unfold nativeSquareRoot
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, Nat.cast_mul]

/-- The native square root is nonzero for positive `q` and width. -/
theorem nativeSquareRoot_live {q width : ℕ} (positive : 0 < q) (wide : 0 < width) : nativeSquareRoot q width ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.mul_pos positive wide))).ne'

namespace NativeSquareComparisonFrame

variable (F : NativeSquareComparisonFrame embed conj rowChart columnChart)

end NativeSquareComparisonFrame
end SymPlGH.TwoSorted.FieldReaderCycle
