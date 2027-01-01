module

public import SymPlGH.Core.PoweredOppositeDiagonalMatch
public import SymPlGH.Problem.NativeFine.NativeFineSelfRatio
public import SymPlGH.Problem.Native.NativePoweredRangePair

/-!
# The original left class tests for the higher right carry

The mixed four-cycle's diagonal is the conjugate power row.
The right fine class phases place that row in the charged carry.
Within a left fine class the rows differ by one nonzero phase,
so every colour of that class has the same matching test.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open SymPlGH.CopyPartition SymPlGH.Envelope Matrix
open scoped Matrix Classical

variable {q period half : ℕ} {P : Presentation q q} (embed : P.field.K →+* ℂ)
  (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))

local notation "leftRows" => leftPowerRows P 2
local notation "rightRows" => rightPowerConjugateRows (P := P) conj 2
local notation "leftLabel" => fieldReaderClass leftRows
local notation "rightLabel" => fieldReaderClass rightRows
local notation "Left" => FieldReaderClass leftRows
local notation "Right" => FieldReaderClass rightRows
local notation "Power[" k "]" => leftPowerSourceMatrix embed k

include compatible in
/-- The original higher opposite crossing has a common nonzero
test for every neutral left fine class in the charged right chart. -/
theorem higherOpposite_matches_leftFineClasses
    (a b : Fin period) (source : a.val ≡ (2*half) + b.val [MOD period])
    (positive : 0 < q) (aHadamard : (Power[Fin.val a]).IsHadamard)
    (bHadamard : (Power[Fin.val b]).IsHadamard)
    (torsion : ∀ x y, P.block x y ^ period = 1)
    (unit : ∀ x y, star (embed (P.block x y)) * embed (P.block x y) = 1)
    (leftFine : FieldReaderClassChart conj leftRows q)
    (rightFine : FieldReaderClassChart conj rightRows q) [Fintype Right] :
    let W := phasedClassChart rightLabel rightFine.width
      (fun y => embed (fieldReaderPhase conj rightRows q y ^ half))
    let χ := restrictProbePassage W ((q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b)
    ∀ j : Left, ∃ u : Right → ℂ, u ≠ 0 ∧ ∀ x, leftLabel x = j →
      χ *ᵥ (fun p => ((Pi.single x 1) : Fin q → ℂ) p.1 * u p.2) =
        fun p => u p.1 * ((Pi.single x 1) : Fin q → ℂ) p.2 := by
  intro W χ j
  let _ : Nonempty (Fin q) := ⟨⟨0,positive⟩⟩
  let R := (q : ℂ)⁻¹ • leftChargedCycleMatrix embed a b
  let rep := fieldReaderRepresentative leftRows j
  let row (x : Fin q) : Fin q → ℂ := fun y => embed (conj (P.block x y ^ (2*half)))
  have step (x y : Fin q) : Power[Fin.val a] x y = Power[2*half] x y * Power[Fin.val b] x y := by
    change embed (P.block x y ^ a.val) = embed (P.block x y ^ (2*half)) * embed (P.block x y ^ b.val)
    rw [← map_mul,← pow_add,pow_eq_pow_of_modEq source (torsion x y)]
  have diag (x : Fin q) : poweredLeftRatio (Power[Fin.val a]) (Power[Fin.val b]) x x = row x := by
    rw [poweredLeftRatio_diagonal_of_quotient _ _ _ step
      (fun i k => Unitary.star_mul_self_of_mem (bHadamard.apply_mem i k))]
    funext y
    exact (compatible _).symm
  have read (x y : Fin q) :
      row x y = embed (fieldReaderPhase conj rightRows q y ^ half) *
        row x (fieldReaderRepresentative rightRows (rightLabel y)) := by
    rw [← map_mul]
    apply congrArg embed
    have power (u : Fin q) : conj (P.block x u ^ (2*half)) = (rightRows u x)^half := by
      unfold rightPowerConjugateRows
      rw [pow_mul,map_pow]
    change conj (P.block x y ^ (2*half)) = _ * conj (P.block x _ ^ (2*half))
    rw [power y,power (fieldReaderRepresentative rightRows (rightLabel y)),← mul_pow]
    exact congrArg (fun z : P.field.K => z^half) (rightFine.row y x)
  have vIso : Wᴴ * W = 1 := by
    have count (k : Right) : (Finset.univ.filter fun x => rightLabel x = k).card = rightFine.width := by
      rw [← fieldReaderClass_representative rightRows k]
      exact rightFine.size (fieldReaderRepresentative rightRows k)
    have phase (y : Fin q) :
        star (embed (fieldReaderPhase conj rightRows q y ^ half)) *
          embed (fieldReaderPhase conj rightRows q y ^ half) = 1 := by
      rw [map_pow,star_pow, ← mul_pow,mul_comm, ← compatible, ← map_mul,rightFine.unit,map_one,one_pow]
    exact phasedClassChart_isometry _ _ rightFine.width_pos count _ phase
  have occupied (x : Fin q) : (W*Wᴴ) *ᵥ row x = row x := by
    let coordinate (i : Right) := row x (fieldReaderRepresentative rightRows i)
    have eq : W *ᵥ (balancedCopyScale rightFine.width • coordinate) = row x :=
      phasedClassChart_mulVec_of_fibrePhase _ _ rightFine.width_pos _ _ _ (read x)
    rw [← eq,Matrix.mulVec_mulVec,Matrix.mul_assoc,vIso,Matrix.mul_one]
  have rowUnit (x y : Fin q) : star (row x y) * row x y = 1 := by
    dsimp only [row]
    rw [compatible,star_star,map_pow,star_pow,← mul_pow,mul_comm,unit,one_pow]
  have blocks : CheckerboardBlockProjections R := powered_left_ratio_block_projections aHadamard bHadamard R
    (leftChargedCycle_normalizedBlock embed a b)
  let u := Wᴴ *ᵥ row rep
  have uLive : u ≠ 0 := by
    intro zero
    have test := occupied rep
    rw [← Matrix.mulVec_mulVec,show Wᴴ *ᵥ row rep = u from rfl,zero,Matrix.mulVec_zero] at test
    have h := rowUnit rep ⟨0,positive⟩
    rw [← congrFun test ⟨0,positive⟩,Pi.zero_apply,star_zero,zero_mul] at h
    exact zero_ne_one h
  refine ⟨u,uLive,fun x hx => ?_⟩
  let β := fieldReaderPhase conj leftRows q x
  let μ := star (embed (β ^ half))
  have βLive : embed β ≠ 0 := by
    intro zero
    have h := congrArg embed (leftFine.unit x)
    rw [map_mul,show embed (fieldReaderPhase conj leftRows q x) = embed β from rfl,zero,zero_mul,map_one] at h
    exact zero_ne_one h
  have μLive : μ ≠ 0 := star_ne_zero.mpr (by rw [map_pow]; exact pow_ne_zero _ βLive)
  have shared : row x = μ • row rep := by
    funext y
    have eq : P.block x y ^ (2*half) = β^half * P.block rep y ^ (2*half) := by
      rw [pow_mul,pow_mul,← mul_pow]
      have base := leftFine.row x y
      rw [hx] at base
      change P.block x y ^ 2 = β * P.block rep y ^ 2 at base
      exact congrArg (fun z : P.field.K => z^half) base
    simp only [row,compatible,μ,Pi.smul_apply,smul_eq_mul,eq,map_mul,star_mul]
    exact mul_comm _ _
  have act := poweredOppositePassage_matches_diagonal R blocks W x (row x) (rowUnit x)
    (by rw [leftChargedCycle_normalizedBlock embed a b x x,diag]) (occupied x)
  dsimp only at act
  rw [shared,Matrix.mulVec_smul,show Wᴴ *ᵥ row rep = u from rfl] at act
  have inScale : (fun p : Fin q × Right => ((Pi.single x 1) : Fin q → ℂ) p.1 * (μ • u) p.2) =
      μ • (fun p : Fin q × Right => ((Pi.single x 1) : Fin q → ℂ) p.1 * u p.2) := by
    funext p
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have outScale : (fun p : Right × Fin q => (μ • u) p.1 * ((Pi.single x 1) : Fin q → ℂ) p.2) =
      μ • (fun p : Right × Fin q => u p.1 * ((Pi.single x 1) : Fin q → ℂ) p.2) := by
    funext p
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [inScale,outScale,Matrix.mulVec_smul] at act
  exact (smul_right_injective (M := Right × Fin q → ℂ) μLive) act

end SymPlGH.TwoSorted.FieldReaderCycle
