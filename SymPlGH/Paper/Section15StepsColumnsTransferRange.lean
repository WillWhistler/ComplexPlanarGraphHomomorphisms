module

public import SymPlGH.Paper.Section15StepsColumnsTransferIota
public import SymPlGH.Paper.Section15StepsStringPassagesProofSucc

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.36 (7e) on the other side: the passage through the transfer wire of the mirror leg is a passage on its range

The passage `c_{𝒥'} = κ⁻¹ (ι^* ⊗ 1) c_{𝒱'} (1 ⊗ ι)` is the passage `c_{𝒱'}` carried across `Θ = ι^*`; `c_{𝒱'}` is a
passage letter by letter, and it commutes with `Q_ι` by the range step. Hence `c_{𝒥'}` is a passage on the range of
`l(p) r(p)`.

* `fineSelfR_magic`: the self-passage `σ'` of the fine classes of columns has a magic array of projections;
* `hostZPassR_onRange`, `transferAmbPassC_onRange`: `c_{Z'}` and `c_{𝒱'}` are passages;
* `transferPassC_onRange`: `PassageOnRange (transferProjC M k r) (transferPassC M k r)`.
-/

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
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ)
  (r : Fin k)


theorem onRange_one_kronC {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {c : Matrix ((X × Y) × pair.leftSupport) (pair.leftSupport × (X × Y)) ℂ}
    (h : PassageOnRange ((1 : Matrix X X ℂ) ⊗ₖ (1 : Matrix Y Y ℂ)) c) :
    PassageOnRange (1 : Matrix (X × Y) (X × Y) ℂ) c := by
  rwa [Matrix.one_kronecker_one] at h

/-- **The self-passage `σ'` of the fine classes of columns has a magic array of projections**: the conjugate of that
of the self-passage `R_R` of the family. -/
theorem fineSelfR_magic : CheckerboardBlockProjections (fineSelfR M) := by
  have hu := rowUnit_of_unit M.shostLawsR.r_unit
  have unit : ∀ a, ∑ x, passageBlock (M.family.exchange true true).exchange a x = 1 := by
    intro a
    calc ∑ x, passageBlock (M.family.exchange true true).exchange a x
        = (∑ x, (passageBlock (M.family.exchange true true).exchange a x).map star).map star := by
          ext i j; simp [Matrix.sum_apply]
      _ = (1 : Matrix pair.leftSupport pair.leftSupport ℂ).map star := by
          rw [show ∑ x, (passageBlock (M.family.exchange true true).exchange a x).map star = 1 from hu a]
      _ = 1 := by ext i j; simp [Matrix.one_apply, apply_ite (star : ℂ → ℂ)]
  exact checkerboard_map_star (checkerboardBlockProjections_of_copyNatural _ (M.family.exchange true true).iso
    (M.family.exchange true true).coiso (M.family.exchange true true).copyLeft unit)

/-- **The passage `c_{Z'}` of the host of the mirror leg is a passage.** -/
theorem hostZPassR_onRange : PassageOnRange (1 : Matrix (pair.leftSupport × Fin q) (pair.leftSupport × Fin q) ℂ) (hostZPassR M) := by
  rw [show hostZPassR M = sideHostPass M.rightSide from rfl, sideHostPass_eq_successive M.rightSide]
  exact onRange_one_kronC (passageOnRange_successive (passageOnRange_one_of_blocks (fineSelfR_magic M))
    (passageOnRange_one_of_blocks (transitS_blocks charts.left charts.leftForm M.hadamard.transpose).1))

/-- **The passage `c_{𝒱'}` of the fine classes of columns through `𝒱'` is a passage.** -/
theorem transferAmbPassC_onRange :
    PassageOnRange (1 : Matrix (VCoordC M k) (VCoordC M k) ℂ) (transferAmbPassC M k) := by
  have hc := passageOnRange_one_of_blocks (cornerPassR_laws M).1
  have hm := passageOnRange_one_of_blocks (corner_wireR M 1 0).2.2.2.2.2.2.1
  have hx := passageOnRange_one_of_blocks (SymPlGH.Paper.StepsDualYB.blocks_of_isPassage
    (exchange_isPassageC (pair := pair) (T := (outerCodeFamily _ _ M.hL M.hR).Tup (listL k))))
  exact onRange_one_kronC (passageOnRange_successive hx (onRange_one_kronC (passageOnRange_successive hm
    (onRange_one_kronC (passageOnRange_successive (hostZPassR_onRange M) hc)))))

theorem transferScaleC_sq_real :
    star ((transferScaleC (pair := pair) (q := q)) ^ 2) = (transferScaleC (pair := pair) (q := q)) ^ 2 := by
  simp [transferScaleC, star_pow]

theorem transferPassC_eq_thetaPass :
    transferPassC M k r = thetaPass ((transferScaleC (pair := pair) (q := q)) ^ 2) (transferIotaVC M k r)ᴴ
      (transferAmbPassC M k) := by
  rw [transferPass_eqC, thetaPass, conjTranspose_conjTranspose]

/-- **The data of the compression to the transfer wire of the mirror leg**: `ι^* ι = κ l(p) r(p)`, `ι ι^* = κ Q_ι`. -/
theorem transferThetaC_data :
    ThetaData ((transferScaleC (pair := pair) (q := q)) ^ 2) (transferIotaVC M k r)ᴴ (transferProjC M k r)
      (transferRangeProjC M k r) 1 := by
  have hQ := rangeProj_isOrthProjectionC M k r
  refine ⟨pow_ne_zero 2 (transferScale_ne_zeroC (pair := pair) (q := q)), transferScaleC_sq_real, ?_, ?_,
    transferProj_selfAdjointC M k r, transferProj_idemC M k r, hQ.hermitian, hQ.idempotent, conjTranspose_one,
    Matrix.mul_one _⟩
  · rw [conjTranspose_conjTranspose]; exact iotaV_isometryC M k r
  · rw [conjTranspose_conjTranspose]; exact rangeProj_eqC M k r

/-- **The passage through the transfer wire of the mirror leg is a passage on its range** (Lemma 15.36 on the other
side). -/
theorem transferPassC_onRange
    (finite : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r))) :
    PassageOnRange (transferProjC M k r) (transferPassC M k r) := by
  rw [transferPassC_eq_thetaPass]
  exact (transferThetaC_data M k r).onRange (transferAmbPassC_onRange M k) (transfer_range_stepC M k r finite)

end Corner

end SymPlGH.Paper.Section15Steps
