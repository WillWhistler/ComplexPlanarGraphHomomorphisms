module

public import SymPlGH.Paper.Section15StepsTransferLetters
public import SymPlGH.Paper.Section15StepsColumnsTransferActions

/-!
# Lemma 15.36 (7e) on the other side: the actions of the fine classes of columns on the two letters of `𝒥'`

The left and the right action of the fine classes of columns on the transfer wire `𝒥'`, multiplying the first,
respectively the second letter `A'` by the indicator of a fine class, commute with the passages: `ι` carries them to
the actions on the letters `Ȳ'` and `Y'` of `𝒱'`, which commute with the passages by (7c) on the other side.

* `transferPass_lettersC`: the two commutations, in the form of 7g (ii), with the self-passage `σ'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

theorem transferFirstAction_eqC (k : ℕ) :
    transferFirstActionC M k = actLeft fun φ =>
      (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
  ext ⟨z, ⟨i, j⟩⟩ ⟨φ, ⟨z', ⟨i', j'⟩⟩⟩
  simp [transferFirstActionC, actLeft, kroneckerMap_apply, Matrix.one_apply]

theorem transferLastAction_eqC (k : ℕ) :
    transferLastActionC M k = actRight fun φ =>
      (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ) := by
  ext ⟨z, ⟨i, j⟩⟩ ⟨⟨z', ⟨i', j'⟩⟩, φ⟩
  simp [transferLastActionC, actRight, kroneckerMap_apply, Matrix.one_apply, mul_assoc]

theorem transferProj_comm_firstC (k : ℕ) (r : Fin k) (φ : pair.leftSupport) :
    transferProjC M k r * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) * transferProjC M k r := by
  rw [transferProj_eqC, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, legColAction_comm_AR M]

theorem transferProj_comm_lastC (k : ℕ) (r : Fin k) (φ : pair.leftSupport) :
    transferProjC M k r * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ)) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ)) * transferProjC M k r := by
  rw [transferProj_eqC, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1
  rw [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, legColAction_comm_AR M]

/-- The projection `l(p) r(p)` fixes the passage `c_𝒥` from the left. -/
theorem transferProj_mul_passC (k : ℕ) (r : Fin k) :
    (transferProjC M k r ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * transferPassC M k r =
      transferPassC M k r := by
  have h : transferProjC M k r * (transferIotaVC M k r)ᴴ = (transferIotaVC M k r)ᴴ := by
    have e := congrArg conjTranspose (iotaV_projC M k r)
    rwa [conjTranspose_mul, transferProj_selfAdjointC] at e
  rw [transferPassC, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, h,
    Matrix.one_mul]

/-- **Lemma 15.36, the actions of the fine classes of columns on the two letters of the transfer wire commute with
the passages**, in the form of 7g (ii). The finite-type input is that of the range step. -/
theorem transferPass_lettersC (k : ℕ) (r : Fin k)
    (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r))) :
    transferPass_letters_statementC M k r := by
  have hc := iota_commutesPassC M k r hfin
  have hκ := pow_ne_zero 2 (transferScale_ne_zeroC (pair := pair) (q := q))
  have hιι := iotaV_isometryC M k r
  have hPc := transferProj_mul_passC M k r
  constructor
  · have hV : CommutesPass (successiveCarrierPassage (fineSelfR M) (transferAmbPassC M k)) (transferAmbPassC M k)
        (actLeft fun φ => (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
          (cornerJDualR (charts := charts) φ ⊗ₖ
            (1 : Matrix ((pair.leftSupport × Fin q) × pair.leftSupport) _ ℂ))) := by
      rw [transferAmbPass_eqC]
      exact actLeft_prefix_exchange (actLeft_suffix (dual_actions_commutesPassR M).1)
    have h := actLeft_compress hκ hιι hPc hc (fun φ => iotaV_firstC M φ k r)
      (fun φ => transferProj_comm_firstC M k r φ) hV
    rw [transferFirstAction_eqC]
    exact h
  · have hV : CommutesPass (successiveCarrierPassage (transferAmbPassC M k) (fineSelfR M)) (transferAmbPassC M k)
        (actRight fun φ => (1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
          ((1 : Matrix pair.leftSupport _ ℂ) ⊗ₖ
            ((1 : Matrix (pair.leftSupport × Fin q) _ ℂ) ⊗ₖ cornerJR charts φ))) := by
      rw [transferAmbPass_eqC]
      exact actRight_prefix (actRight_prefix (actRight_prefix (corner_actions_commutesPassR M).2))
    have h := actRight_compress hκ hιι hPc hc (fun φ => iotaV_lastC M φ k r)
      (fun φ => transferProj_comm_lastC M k r φ) hV
    rw [transferLastAction_eqC]
    exact h

end Corner

end SymPlGH.Paper.Section15Steps
