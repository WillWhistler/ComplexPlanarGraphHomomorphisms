module

public import SymPlGH.Core.PoweredSourceCubeFromRanges
public import SymPlGH.Problem.Native.NativePoweredRangePair
public import SymPlGH.Problem.Native.NativePoweredRatioShore

/-!
# Ratio support on the aligned original power charts

On each shore the physical diamond calibrates the ratios on the
literal powered class projection. The two Gram identities identify
those projections with the chosen right chart and its normalized
left image. Shore exchange conjugates the corresponding ratio.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix BigOperators Classical

variable {q power : ℕ} {P : Presentation q q}

local notation "read" => P.field.complexEmbedding
local notation "Power[" n "]" => leftPowerSourceMatrix read n

private theorem leftPowerSourceMatrix_gram
    {conj : P.field.K →+* P.field.K}
    (chart : FieldReaderClassChart conj (leftPowerRows P power) q)
    [Fintype (FieldReaderClass (leftPowerRows P power))]
    (compatible : ∀ z, read (conj z) = star (read z)) :
    let J := fieldClassInclusion chart read
    Power[power] * (Power[power])ᴴ = ((q : ℂ) * (chart.width : ℂ)) • (J * Jᴴ) := by
  intro J
  calc
    _ = (fieldReaderGramMatrix conj (leftPowerRows P power)).map read := by
      ext x y
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, leftPowerSourceMatrix,
        Matrix.of_apply, Matrix.map_apply, fieldReaderGramMatrix, fieldReaderGram_embed read conj compatible]
    _ = _ := fieldReaderGram_eq_classInclusion_projector chart read compatible

private theorem scaledIdempotents_eq {C : Type*} [Fintype C]
    (U V : Matrix C C ℂ) (u v : ℂ) (liveU : u ≠ 0) (liveV : v ≠ 0)
    (squareU : U * U = U) (squareV : V * V = V)
    (scale : u • U = v • V) :
    U = V := by
  have uv : U * V = V := by
    apply smul_right_injective _ liveV
    calc
      _ = U * (v • V) := (Matrix.mul_smul _ _ _).symm
      _ = U * (u • U) := by rw [← scale]
      _ = _ := by rw [Matrix.mul_smul, squareU, scale]
  have vu : U * V = U := by
    apply smul_right_injective _ liveU
    calc
      _ = (u • U) * V := (Matrix.smul_mul _ _ _).symm
      _ = (v • V) * V := by rw [scale]
      _ = _ := by rw [Matrix.smul_mul, squareV, ← scale]
  exact vu.symm.trans uv

private theorem inclusionProjection_idempotent {C W : Type*} [Fintype C] [Fintype W] [DecidableEq W]
    (J : Matrix C W ℂ) (isometry : Jᴴ * J = 1) :
    (J * Jᴴ) * (J * Jᴴ) = J * Jᴴ := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc J, isometry, Matrix.mul_one]

private theorem complexMatrix_transpose :
    P.transpose.complexMatrix = (P.complexMatrix)ᵀ := rfl

private theorem leftPowerSourceMatrix_transpose (a : ℕ) :
    leftPowerSourceMatrix P.transpose.field.complexEmbedding a = (Power[a])ᵀ := rfl

private theorem conjugate_transposed_left_gram (M : Matrix (Fin q) (Fin q) ℂ) :
    (Mᵀ * (Mᵀ)ᴴ).map (starRingEnd ℂ) = Mᴴ * M := by
  rw [Matrix.map_mul]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    starRingEnd_apply, star_star]

variable {R : ResiduePalette P} {period phasePeriod : ℕ}
  {conj : P.field.K →+* P.field.K}
  (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := P) conj power) q)
  [Fintype (FieldReaderClass (rightPowerConjugateRows (P := P) conj power))]

/-- The ratio-support hypotheses of the marked source cube follow
from actual finite raw type on the two original ordered binary
contours. The right chart is the chosen original one, and the
other chart is its image under the actual normalized power. -/
theorem poweredRangeRatioSupports_of_frt
    (a b : ℕ) (source : a ≡ power + b [MOD period])
    (positive : 0 < period) (qPositive : 0 < q)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (compatible : ∀ z, read (conj z) = star (read z))
    (torsion : ∀ i j, P.block i j ^ period = 1)
    (phasePositive : 0 < phasePeriod) (coprime : a.Coprime phasePeriod)
    (phaseTorsion : ∀ i j, P.block i j ^ phasePeriod = 1)
    (hadamard : (P.complexMatrix).IsHadamard)
    (mirror : MarkedMirrorPlacement R)
    (edge : ∀ i j, P.block i j ^ (mirror.period-1) = conj (P.block i j))
    (left : ∀ m i, P.leftFields.get (mirror.leftLabel m) i = conj (P.leftFields.get m i))
    (right : ∀ m j, P.rightFields.get (mirror.rightLabel m) j = conj (P.rightFields.get m j))
    (finiteL : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite)
    (finiteR : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => true)).Finite) :
    let J := fieldClassInclusion chart read
    let K := ((Real.sqrt ((q : ℝ) * (chart.width : ℝ)) : ℂ)⁻¹) • (Power[power] * J)
    PoweredRangeRatioSupports (Power[a]) (Power[b]) J K := by
  intro J K
  have finiteL' : (ResidueBoundaryGadget.rays R
      (operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false))).Finite := by
    have word : operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false) =
        (fun _ : Fin 2 => false) := funext fun i => by fin_cases i <;> rfl
    rwa [word]
  have finiteMirrorL := ResidueBoundaryGadget.finite_rays_transpose R
    (fun _ : Fin 2 => true)
    (operatorContour (fun _ : Fin 1 => false) (fun _ : Fin 1 => false))
    (fun i => by fin_cases i <;> rfl) finiteR
  have finiteMirrorR := ResidueBoundaryGadget.finite_rays_transpose R (fun _ : Fin 2 => false)
    (fun _ : Fin 2 => true) (fun _ => rfl) finiteL
  have mirrorHadamard : (P.transpose.complexMatrix).IsHadamard := by
    rw [complexMatrix_transpose]
    exact hadamard.transpose
  have unit (i j : Fin q) : ‖read (P.block i j)‖ = 1 := by
    have root : read (P.block i j) ^ period = 1 := by
      rw [← map_pow, torsion, map_one]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨period,positive,root⟩).norm_eq_one
  let leftChart := Classical.choice (nonempty_leftPowerClassChart_of_frt read conj compatible mirror
    edge left right power qPositive qPositive unit finiteL')
  let mirrorChart := Classical.choice (nonempty_leftPowerClassChart_of_frt
    P.transpose.field.complexEmbedding conj compatible mirror.swapShores
    (fun i j => edge j i) right left power qPositive qPositive (fun i j => unit j i) finiteMirrorL)
  let _ : Fintype (FieldReaderClass (leftPowerRows P power)) := Fintype.ofFinite _
  let _ : Fintype (FieldReaderClass (leftPowerRows P.transpose power)) := Fintype.ofFinite _
  let L := fieldClassInclusion leftChart read
  let T := fieldClassInclusion mirrorChart P.transpose.field.complexEmbedding
  obtain ⟨jIso,kIso,_,_,rightGram,leftGram⟩ :=
    rightPowerSourceMatrix_rangePair read conj chart compatible qPositive
  have mass_live (n : ℕ) (positiveWidth : 0 < n) : (q : ℂ) * (n : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr qPositive.ne') (Nat.cast_ne_zero.mpr positiveWidth.ne')
  have leftAligned : L * Lᴴ = K * Kᴴ :=
    scaledIdempotents_eq _ _ _ _ (mass_live _ leftChart.width_pos) (mass_live _ chart.width_pos)
      (inclusionProjection_idempotent L (fieldClassInclusion_isometry leftChart read compatible))
      (inclusionProjection_idempotent K kIso)
      ((leftPowerSourceMatrix_gram leftChart compatible).symm.trans leftGram)
  let U := T * Tᴴ
  let V := U.map (starRingEnd ℂ)
  have mirrorGram : ((q : ℂ) * (mirrorChart.width : ℂ)) • V =
      ((q : ℂ) * (chart.width : ℂ)) • (J * Jᴴ) := by
    have initial := leftPowerSourceMatrix_gram (P := P.transpose) (power := power) mirrorChart compatible
    rw [leftPowerSourceMatrix_transpose] at initial
    have mapped := congrArg (fun M : Matrix (Fin q) (Fin q) ℂ => M.map (starRingEnd ℂ)) initial
    rw [conjugate_transposed_left_gram, rightGram, Matrix.map_smul' _ _ _ (map_mul _), map_mul,
      map_natCast, map_natCast] at mapped
    exact mapped.symm
  have rightAligned : V = J * Jᴴ :=
    scaledIdempotents_eq _ _ _ _ (mass_live _ mirrorChart.width_pos) (mass_live _ chart.width_pos)
      (by
        change U.map (starRingEnd ℂ) * U.map (starRingEnd ℂ) = _
        rw [← Matrix.map_mul, inclusionProjection_idempotent T
          (fieldClassInclusion_isometry mirrorChart P.transpose.field.complexEmbedding compatible)])
      (inclusionProjection_idempotent J jIso) mirrorGram
  constructor
  · intro z k
    let v := poweredRightRatio (leftPowerSourceMatrix P.transpose.field.complexEmbedding a)
      (leftPowerSourceMatrix P.transpose.field.complexEmbedding b) z k
    have conjugate : (starRingEnd ℂ) ∘ v = poweredLeftRatio (Power[a]) (Power[b]) z k := by
      funext i
      simp only [v, leftPowerSourceMatrix_transpose, Function.comp_apply, poweredRightRatio,
        poweredLeftRatio, Matrix.transpose_apply, starRingEnd_apply, star_mul, star_star, mul_comm]
    have values := poweredRightRatio_classSupport (R := R.transpose) mirrorChart a b source positive
      qPositive rightPeriod leftPeriod compatible (fun i j => torsion j i)
      phasePositive coprime (fun i j => phaseTorsion j i) mirrorHadamard finiteMirrorR z k
    have transfer : (starRingEnd ℂ) ∘ (U *ᵥ v) = (J * Jᴴ) *ᵥ poweredLeftRatio (Power[a]) (Power[b]) z k := by
      funext i
      rw [Function.comp_apply, RingHom.map_mulVec, conjugate, ← rightAligned]
    change U *ᵥ v = v ∨ U *ᵥ v = 0 at values
    rcases values with fixed | vanish
    · left
      rw [← transfer, fixed, conjugate]
    · right
      rw [← transfer, vanish]
      funext i
      exact map_zero (starRingEnd ℂ)
  · intro w l
    rw [← leftAligned]
    exact poweredRightRatio_classSupport leftChart a b source positive qPositive leftPeriod rightPeriod
      compatible torsion phasePositive coprime phaseTorsion hadamard finiteR w l

end SymPlGH.TwoSorted.FieldReaderCycle
