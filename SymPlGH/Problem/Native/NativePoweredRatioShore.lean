module

public import SymPlGH.Core.PoweredSourceCubeRangeOverlap
public import SymPlGH.Problem.CyclotomicRootSumPowers
public import SymPlGH.Problem.Native.NativeCoarseDiamond

/-!
# Powered ratios on the physical row range

The class averages of the unpowered ratios survive coprime powers.
The literal power bundle contributes a phase on each row and a
constant on each class. Conjugating the averaging projection by
the row phases gives exactly the placed left range projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Envelope

open SymPlGH.Core
open scoped BigOperators Classical Matrix

variable {C I K : Type*} [Fintype C] [Fintype I] [Field K]
  {conj : K →+* K} {V : C → I → K} {mass : ℕ}
  (chart : FieldReaderClassChart conj V mass) (embed : K →+* ℂ)
  [Fintype (FieldReaderClass V)]

local notation "classes" => Setoid.ker (fieldReaderClass V)
local notation "phase" => (fun i => embed (fieldReaderPhase conj V mass i))
local notation "average" => Matrix.map (matrixClassAverage classes) Complex.ofRealHom
local notation "inclusion" => fieldClassInclusion chart embed

/-- Multiplication by the original phases intertwines the ordinary
class average and the exact field-class projection. -/
theorem fieldClassInclusion_phase_mulVec
    (compatible : ∀ z, embed (conj z) = star (embed z)) (v : C → ℂ) :
    (inclusion * inclusionᴴ) *ᵥ (fun i => phase i * v i) =
      fun i => phase i * (average *ᵥ v) i := by
  have move : (inclusion * inclusionᴴ) * Matrix.diagonal phase =
      Matrix.diagonal phase * average := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have widthLive : (chart.width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chart.width_pos.ne'
    apply mul_left_cancel₀ widthLive
    rw [← mul_assoc (chart.width : ℂ)]
    have phaseGram := normalizedClassDecoder_width_smul_gram
      (fieldReaderClass V) phase chart.width chart.width_pos i j
    change (chart.width : ℂ) * (inclusion * inclusionᴴ) i j = _ at phaseGram
    rw [phaseGram]
    have classSize := (fieldReaderClassSize_card V i).trans (chart.size i)
    have unit : phase j * star (phase j) = 1 := by
      simpa only [map_mul, compatible, map_one] using congrArg embed (chart.unit j)
    by_cases same : fieldReaderClass V i = fieldReaderClass V j
    · have related : (classes).r i j := same
      simp only [ite_eq_left same, Matrix.map_apply, matrixClassAverage, ite_eq_left related, classSize]
      change (phase i * star (phase j)) * phase j =
        (chart.width : ℂ) * (phase i * (↑((chart.width : ℝ)⁻¹) : ℂ))
      rw [Complex.ofReal_inv, Complex.ofReal_natCast]
      calc
        _ = phase i := by rw [mul_assoc, mul_comm (star (phase j)), unit, mul_one]
        _ = _ := by
          rw [mul_left_comm (chart.width : ℂ), mul_inv_cancel₀ widthLive, mul_one]
    · simp [same, matrixClassAverage]
  have diagonal (x : C → ℂ) : Matrix.diagonal phase *ᵥ x = fun i => phase i * x i :=
    funext fun i => Matrix.mulVec_diagonal _ _ i
  calc
    _ = (inclusion * inclusionᴴ) *ᵥ (Matrix.diagonal phase *ᵥ v) := by rw [diagonal]
    _ = ((inclusion * inclusionᴴ) * Matrix.diagonal phase) *ᵥ v := Matrix.mulVec_mulVec _ _ _
    _ = _ := by rw [move, ← Matrix.mulVec_mulVec, diagonal]

end SymPlGH.Envelope

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.Core SymPlGH.CopyPartition SymPlGH.Envelope
open scoped BigOperators Matrix Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {power period phasePeriod : ℕ} {conj : P.field.K →+* P.field.K}
  (chart : FieldReaderClassChart conj (leftPowerRows P power) q)
  [Fintype (FieldReaderClass (leftPowerRows P power))]

local notation "read" => P.field.complexEmbedding
local notation "Base" => Presentation.complexMatrix P
local notation "V" => leftPowerRows P power
local notation "classes" => Setoid.ker (fieldReaderClass V)
local notation "phase" => (fun i => read (fieldReaderPhase conj V q i))
local notation "Power[" n "]" => leftPowerSourceMatrix read n

/-- The actual right-side ratio lies wholly in the placed left
range or has zero projection to that range. The physical period
governs the bundles, while the exponent is coprime to the entry
torsion period used for the cyclotomic sum. -/
theorem poweredRightRatio_classSupport
    (a b : ℕ) (source : a ≡ power + b [MOD period])
    (positive : 0 < period) (qPositive : 0 < q)
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (compatible : ∀ z, read (conj z) = star (read z))
    (torsion : ∀ i j, P.block i j ^ period = 1)
    (phasePositive : 0 < phasePeriod) (coprime : a.Coprime phasePeriod)
    (phaseTorsion : ∀ i j, P.block i j ^ phasePeriod = 1)
    (hadamard : Matrix.IsHadamard Base)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => true)).Finite)
    (w l : Fin q) :
    let J := fieldClassInclusion chart read
    let v := poweredRightRatio (Power[a]) (Power[b]) w l
    (J * Jᴴ) *ᵥ v = v ∨ (J * Jᴴ) *ᵥ v = 0 := by
  intro J v
  let u := originalColumnRatio Base w l
  let reference (i : Fin q) := read (V (fieldReaderRepresentative V (fieldReaderClass V i)) l)
  let coeff (i : Fin q) := reference i * u i ^ a
  let average := (matrixClassAverage classes).map Complex.ofRealHom
  have sameReference (i j : Fin q) (same : (classes).r i j) :
      reference i = reference j := by
    change fieldReaderClass V i = fieldReaderClass V j at same
    dsimp only [reference]
    rw [same]
  have identify : v = fun i => phase i * coeff i := by
    funext i
    have quotient : read (P.block i l ^ a) = read (V i l) * read (P.block i l ^ b) := by
      change _ = read (P.block i l ^ power) * read (P.block i l ^ b)
      rw [← map_mul, ← pow_add, pow_eq_pow_of_modEq source (torsion i l)]
    have unit : read (V i l) * star (read (V i l)) = 1 := by
      change read (P.block i l ^ power) * star (read (P.block i l ^ power)) = 1
      have baseUnit := Unitary.mul_star_self_of_mem (hadamard.apply_mem i l)
      change read (P.block i l) * star (read (P.block i l)) = 1 at baseUnit
      rw [map_pow, star_pow, ← mul_pow, baseUnit, one_pow]
    have row : read (V i l) = phase i * reference i := by
      simpa only [map_mul] using congrArg read (chart.row i l)
    change read (P.block i w ^ a) * star (read (P.block i l ^ b)) = _
    calc
      _ = read (V i l) * (star (read (P.block i l ^ a)) * read (P.block i w ^ a)) := by
        rw [quotient, star_mul]
        calc
          _ = (read (V i l) * star (read (V i l))) *
                (star (read (P.block i l ^ b)) * read (P.block i w ^ a)) := by
            rw [unit, one_mul, mul_comm]
          _ = _ := by ring
      _ = _ := by
        rw [row]
        simp only [coeff, u, originalColumnRatio, Presentation.complexMatrix, mul_pow, map_pow, star_pow]
        ring
  have roots (i : Fin q) : u i ^ phasePeriod = 1 := by
    change (star (read (P.block i l)) * read (P.block i w)) ^ phasePeriod = 1
    rw [mul_pow, ← star_pow, ← map_pow, ← map_pow, phaseTorsion, phaseTorsion, map_one, star_one, mul_one]
  have base := (originalColumnRatio_classAlternatives chart positive qPositive leftPeriod rightPeriod
    compatible torsion hadamard finite w l).2.2
  have fixedOrZero : average *ᵥ coeff = coeff ∨ average *ᵥ coeff = 0 := by
    rcases base with constant | zero
    · left
      apply (matrixClassAverage_map_mulVec_eq_self_iff classes coeff).mpr
      intro i j same
      have equal : u i = u j := constant i j same
      simp only [coeff, sameReference i j same, equal]
    · right
      apply (matrixClassAverage_map_mulVec_eq_zero_iff classes coeff).mpr
      intro i
      let s := matrixAverageClass classes i
      have plain : ∑ j : s, u j = 0 := by
        rw [Finset.sum_coe_sort]
        exact zero i
      have twist := (coprimeRootSum_powers_eq_iff phasePeriod a phasePositive coprime
        1 0 (fun j : s => u j) (fun _ : Unit => (1 : ℂ)) (fun j => roots j) (fun _ => one_pow _)).mpr
      have vanish : ∑ j ∈ s, u j ^ a = 0 := by
        rw [← s.sum_coe_sort (fun j => u j ^ a)]
        simpa only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul] using
          twist (by simpa only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul] using plain)
      change (∑ j ∈ s, reference j * u j ^ a) = 0
      calc
        _ = ∑ j ∈ s, reference i * u j ^ a := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [← sameReference i j ((mem_matrixAverageClass classes).mp hj)]
        _ = 0 := by rw [← Finset.mul_sum, vanish, mul_zero]
  rw [identify, fieldClassInclusion_phase_mulVec chart read compatible coeff]
  rcases fixedOrZero with fixed | vanish
  · exact Or.inl (by rw [fixed])
  · right
    rw [vanish]
    ext i
    simp

end SymPlGH.TwoSorted.FieldReaderCycle
