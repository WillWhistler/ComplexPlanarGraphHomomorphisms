module

public import SymPlGH.Problem.Native.NativeSquareComparisonFrame
public import SymPlGH.Problem.Native.NativeMarkedSourcePacket
public import SymPlGH.Problem.Native.NativeGradedRightCarryFusion

/-!
# The paid square bundle on the original signed cuts

The right cut is the negative square range and the left cut is
its positive counterpart. Their Gram projectors are formed from
the literal two-edge bundle and its genuine adjoint. One ratio
of chart lengths records its square-root normalization, leaving
the two field payments in the original exact presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}

local notation "LC" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "RC" => (Function.Embedding.mk Sum.inr Sum.inr_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "site[" side "]" => (fun _ : Fin 1 => side)
local notation "p[" z "]" => (fun _ : Fin 1 => z)
local notation "d" => ((2 : ℕ) : R.PortCurrent)
local notation "H" => physicalPinChart (leftColourEmbedding q q)
local notation "K" => physicalPinChart (controlEmbedding q q)

variable (control : CheckerboardEncoderControl R true (Function.Embedding.mk Sum.inr Sum.inr_injective :
  Fin q ↪ Fin q ⊕ Fin q) embed)

local notation "conj" => control.conjugate
local notation "LRows" => leftPowerRows P 2
local notation "RRows" => rightPowerConjugateRows (P := P) conj 2
local notation "Left" => FieldReaderClass LRows
local notation "Right" => FieldReaderClass RRows
local notation "mirror" => control.mirror

theorem NativeMarkedSquareComparison.edgeEq (x y : Fin q) : P.block x y ^ ((mirror).period-1) = conj (P.block x y) :=
  embed.injective ((control.edge x y).trans (control.compatible _).symm)
open NativeMarkedSquareComparison

theorem leftEq (m : Fin P.leftFields.length) (x : Fin q) :
    P.leftFields.get ((mirror).leftLabel m) x = conj (P.leftFields.get m x) :=
  embed.injective ((control.left m x).trans (control.compatible _).symm)

theorem rightEq (m : Fin P.rightFields.length) (y : Fin q) :
    P.rightFields.get ((mirror).rightLabel m) y = conj (P.rightFields.get m y) :=
  embed.injective ((control.right m y).trans (control.compatible _).symm)

variable (rowChart : FieldReaderClassChart control.conjugate (leftPowerRows P 2) q)
  (columnChart : FieldReaderClassChart control.conjugate (rightPowerConjugateRows (P := P) control.conjugate 2) q)
  [Fintype (FieldReaderClass (leftPowerRows P 2))]
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) control.conjugate 2))]

local notation "J" => fieldClassInclusion columnChart embed
local notation "L" => fieldClassInclusion rowChart embed
local notation "B" => nativeSquareComparison embed conj rowChart columnChart
local notation "s" => nativeSquareRoot q columnChart.width

/-- The original field payment of a square return. -/
def squareBundleMass (embed : P.field.K →+* ℂ) (q' t : ℕ) (h : 0 < q') (k : 0 < t) : P.field.Kˣ :=
  Units.mk0 ((q' : P.field.K) * (t : P.field.K)) (by
    apply (map_ne_zero embed).mp
    rw [map_mul, map_natCast, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr h.ne') (Nat.cast_ne_zero.mpr k.ne'))

def widthGauge (width : ℕ) (positive : 0 < width) : ℂˣ :=
  Units.mk0 (Real.sqrt (width : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr positive)).ne')

def squareGauge (positive : 0 < q) : ℂˣ :=
  Units.mk0 s (nativeSquareRoot_live positive columnChart.width_pos)

/-- The original negative column cut, with its own square return. -/
def nativeSquareColumnCut (positive : 0 < q) : NativePacketCut R embed site[true] p[-d] Right where
  chart := K * J
  isometry := NativeCarryChart.physicalChart_isometry (colour := RC) J
    (fieldClassInclusion_isometry columnChart embed control.compatible)
  gauge := widthGauge columnChart.width columnChart.width_pos
  projector := rightPowerGram R 2 mirror
  projectorScale := squareBundleMass embed q columnChart.width positive columnChart.width_pos
  projectorRead := rightPowerGram_fullTable embed conj control.compatible mirror (edgeEq control)
    (leftEq control) (rightEq control) 2 columnChart

/-- The positive row cut uses its independently marked square
return. Its chart length includes the normalized bundle's length. -/
def nativeSquareRowCut (positive : 0 < q) : NativePacketCut R embed site[false] p[d] Left where
  chart := H * L
  isometry := NativeCarryChart.physicalChart_isometry (colour := LC) L
    (fieldClassInclusion_isometry rowChart embed control.compatible)
  gauge := squareGauge control columnChart positive * widthGauge columnChart.width columnChart.width_pos
  projector := leftPowerGram R 2 mirror
  projectorScale := squareBundleMass embed q rowChart.width positive rowChart.width_pos
  projectorRead := leftPowerGram_fullTable embed conj control.compatible mirror (edgeEq control)
    (leftEq control) (rightEq control) 2 rowChart

variable (positive : 0 < q)

local notation "X" => nativeSquareColumnCut control columnChart positive
local notation "Y" => nativeSquareRowCut control rowChart columnChart positive

/-- Price the two original marked edges together as the one forward
comparison between the occupied cuts. -/
def nativeSquareToRow : (X).PaidMap Y B where
  placed := markedSourceTurnBundle R 2
  scale := 1
  read := by
    let F := native_square_comparison_frame embed conj rowChart columnChart positive control.compatible
    have gain : (X).multiplier Y 1 = s := by
      change embed 1 * (↑((squareGauge control columnChart positive * (X).gauge) / (X).gauge) : ℂ) = _
      rw [map_one, one_mul, mul_div_cancel_right]
      rfl
    rw [gain, table_map_markedSourceTurnBundle, F.bundle, Matrix.mul_smul, Matrix.smul_mul]
    simp only [nativeSquareColumnCut, nativeSquareRowCut, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Pay the genuine adjoint for the reverse comparison. Its factor
is the square-return coefficient, which is in the original field. -/
def nativeSquareToColumn : (Y).PaidMap X Bᴴ where
  placed := (markedSourceTurnBundle R 2).adjoint mirror
  scale := squareBundleMass embed q columnChart.width positive columnChart.width_pos
  read := by
    let M := (nativeSquareToRow control rowChart columnChart positive)
    let scale := squareBundleMass embed q columnChart.width positive columnChart.width_pos
    change (M.placed.adjoint mirror).table.map embed = _
    have value : (X).multiplier Y 1 = s := by
      change embed 1 * (↑((squareGauge control columnChart positive * (X).gauge) / (X).gauge) : ℂ) = _
      rw [map_one, one_mul, mul_div_cancel_right]
      rfl
    have gain : (Y).multiplier X scale = s := by
      change embed ((q : P.field.K) * (columnChart.width : P.field.K)) *
        (↑((X).gauge / (squareGauge control columnChart positive * (X).gauge)) : ℂ) = _
      rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
        Units.val_inv_eq_inv_val, map_mul, map_natCast, map_natCast, ← nativeSquareRoot_sq]
      change s * s * s⁻¹ = _
      rw [mul_inv_cancel_right₀ (nativeSquareRoot_live positive columnChart.width_pos)]
    rw [gain, M.placed.table_map_adjoint mirror embed control.edge control.left control.right, M.read,
      show M.scale = 1 from rfl,value, Matrix.conjTranspose_smul, nativeSquareRoot_star]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end SymPlGH.TwoSorted.FieldReaderCycle
