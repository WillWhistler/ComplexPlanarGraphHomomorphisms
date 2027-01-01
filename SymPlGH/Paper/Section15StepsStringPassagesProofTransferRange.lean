module

public import SymPlGH.Paper.Section15StepsStringPassagesProofFine
public import SymPlGH.Paper.Section15StepsStringPassagesProofLetters

/-!
# Section 15.11, Lemma 15.36 (7e): the passage through the transfer wire is a passage on its range

The passage `c_𝒥 = κ⁻¹ (ι^* ⊗ 1) c_𝒱 (1 ⊗ ι)` is the passage `c_𝒱` carried across `Θ = ι^*`, with
`Θ Θ^* = κ l(p) r(p)` and `Θ^* Θ = κ Q_ι` (`thetaPass`); `c_𝒱` is a passage letter by letter, and it
commutes with `Q_ι` by the range step. Hence `c_𝒥` is a passage on the range of `l(p) r(p)`.

* `hostZPass_onRange`, `transferAmbPass_onRange`: `c_Z` and `c_𝒱` are passages.
* `transferPass_eq_thetaPass`, `transferTheta_data`.
* `transferPass_onRange`: `PassageOnRange (transferProj M k r) (transferPass M k r)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "S" => pair.rightSupport

theorem onRange_one_kron {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {c : Matrix ((X × Y) × S) (S × (X × Y)) ℂ}
    (h : PassageOnRange ((1 : Matrix X X ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) c) : PassageOnRange (1 : Matrix (X × Y) (X × Y) ℂ) c := by
  rwa [Matrix.one_kronecker_one] at h

/-- **The passage `c_Z` of the host is a passage.** -/
theorem hostZPass_onRange : PassageOnRange (1 : Matrix (S × Fin q) (S × Fin q) ℂ) (hostZPass M) := by
  rw [hostPass_eq_successive]
  exact onRange_one_kron (passageOnRange_successive (passageOnRange_one_of_blocks (fineSelf_magic M))
    (passageOnRange_one_of_blocks (fourCycleS_blocks charts.right charts.rightForm M.hadamard).1))

/-- **The passage `c_𝒱` of the fine classes of rows through `𝒱` is a passage.** -/
theorem transferAmbPass_onRange : PassageOnRange (1 : Matrix (VCoord M k) (VCoord M k) ℂ) (transferAmbPass M k) := by
  have hc := passageOnRange_one_of_blocks (legC_blocks M true)
  have hm := passageOnRange_one_of_blocks (legC_blocks M false)
  have hx := passageOnRange_one_of_blocks (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage
    (exchange_isPassage (pair := pair) (T := (outerCodeFamily _ _ M.hL M.hR).Tup (listR k))))
  exact onRange_one_kron (passageOnRange_successive hx (onRange_one_kron (passageOnRange_successive hm
    (onRange_one_kron (passageOnRange_successive (hostZPass_onRange M) hc)))))

theorem transferScale_sq_real : star ((transferScale (pair := pair) (q := q)) ^ 2) = (transferScale (pair := pair) (q := q)) ^ 2 := by
  simp [transferScale, star_pow]

theorem transferPass_eq_thetaPass :
    transferPass M k r = thetaPass ((transferScale (pair := pair) (q := q)) ^ 2) (transferIotaV M k r)ᴴ
      (transferAmbPass M k) := by
  rw [transferPass_eq, thetaPass, conjTranspose_conjTranspose]

/-- **The data of the compression to the transfer wire**: `ι^* ι = κ l(p) r(p)`, `ι ι^* = κ Q_ι`. -/
theorem transferTheta_data :
    ThetaData ((transferScale (pair := pair) (q := q)) ^ 2) (transferIotaV M k r)ᴴ (transferProj M k r)
      (transferRangeProj M k r) 1 := by
  have hQ := rangeProj_isOrthProjection M k r
  refine ⟨pow_ne_zero 2 (transferScale_ne_zero (pair := pair) (q := q)), transferScale_sq_real, ?_, ?_,
    transferProj_selfAdjoint M k r, transferProj_idem M k r, hQ.hermitian, hQ.idempotent, conjTranspose_one,
    Matrix.mul_one _⟩
  · rw [conjTranspose_conjTranspose]; exact iotaV_isometry M k r
  · rw [conjTranspose_conjTranspose]; exact rangeProj_eq M k r

/-- **The passage through the transfer wire is a passage on its range** (Lemma 15.36). -/
theorem transferPass_onRange
    (finite : FinitePowerRays (transportedProjection (transferAmbPass M k) (transferRangeProj M k r))) :
    PassageOnRange (transferProj M k r) (transferPass M k r) := by
  rw [transferPass_eq_thetaPass]
  exact (transferTheta_data M k r).onRange (transferAmbPass_onRange M k) (transfer_range_step M k r finite)

end Corner

end SymPlGH.Paper.Section15Steps
