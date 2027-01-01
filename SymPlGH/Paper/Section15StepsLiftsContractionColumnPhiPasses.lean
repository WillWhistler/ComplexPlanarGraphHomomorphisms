module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnPhi
public import SymPlGH.Paper.Section15StepsLiftsContractionRowsHost

/-!
# Section 15.11, Lemma 15.42 (8a) on the other side: the middle map `Φ` commutes with the passages

Bending the two outer letters of the corner reading `F = H^* Θ_{V,Vᵛ} ((u ⊗ 1) ⊗ v)` of the gluing map of the host with
the cup of `Ȳ' ⊗ Y'` gives the embedding `ι` of the transfer wire into `𝒱'` (Lemma 15.36), regrouped: `ι = ρ_V Γ`,
`Γ = bend F`. The bent map commutes with the passages. By the contraction identity at `S = V`, `S' = Vᵛ`,
`Θ_{V,Vᵛ} (1 ⊗ Φ ⊗ 1) = ε_{V,Vᵛ} (Θ_{V,Vᵛ} ⊗ Θ_{V,Vᵛ})` after the regrouping, and `ε_{V,Vᵛ}` is the product of the
host, which commutes with the passages; so `ι Φ = ρ_V bend(F (1 ⊗ Φ ⊗ 1))` commutes with them, and cancelling
`ι^* ι = κ l(p) r(p)` gives the statement.

* `cornerBend`, `cornerBend_commutes`, `iotaV_eq_bend`;
* `hostGlue_middle`: `Θ_{V,Vᵛ} ((1 ⊗ Φ) ⊗ 1) = ε_{V,Vᵛ} (Θ_{V,Vᵛ} ⊗ Θ_{V,Vᵛ}) R^*`;
* `middleMap_commutes`: **`Φ` commutes with the passages**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "T'" => pair.leftSupport
local notation "JW" => ListTupC M k × (Fin q × Fin q)
local notation "mateC" => SymPlGH.Paper.StepsDualYB.mate (cornerPassC M)

/-- The cup of `Ȳ' ⊗ Y'`. -/
abbrev cornerCup : T' × T' → ℂ := fun p => SymPlGH.Paper.StepsDualYB.mateCup p ()

/-- **The bent corner reading of the gluing map of the host**: `x ↦ ∑ e_s ⊗ F(e_s ⊗ x ⊗ e_{s'}) ⊗ e_{s'}`. -/
def cornerBend : Matrix ((T' × (ListTupC M k × (T' × Fin q))) × T') JW ℂ :=
  bendMat cornerCup (cornerGlue M k r)

theorem cornerBend_apply (s s' : T') (w : ListTupC M k × (T' × Fin q)) (x : JW) :
    cornerBend M k r ((s, w), s') x = cornerK M k r s s' w x := by
  rw [cornerBend, bendMat_apply, Finset.sum_eq_single s, Finset.sum_eq_single s']
  · simp [cornerCup, SymPlGH.Paper.StepsDualYB.mateCup, Matrix.of_apply, cornerGlue_apply]
  · intro h _ hh; simp [cornerCup, SymPlGH.Paper.StepsDualYB.mateCup, Matrix.of_apply, hh]
  · simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun h _ => ?_
    simp [cornerCup, SymPlGH.Paper.StepsDualYB.mateCup, Matrix.of_apply, Ne.symm hm]
  · simp

/-- **`ι` is the bent corner reading of the gluing map of the host**, regrouped. -/
theorem iotaV_eq_bend : transferIotaVC M k r = regroupV M k * cornerBend M k r := by
  ext ⟨g, s, w, s'⟩ x
  rw [regroupV_mul_apply, cornerBend_apply]
  have h := iotaV_cornerK M k r (Pi.single x 1) g s s' w
  simpa [Matrix.mulVec_single] using h

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))
include hfin

theorem cornerBend_commutes (hk : 0 < k) :
    CommutesPass (transferPassC M k r) (successiveCarrierPassage (successiveCarrierPassage mateC
      (listPass (OF) (listL k) (hostZPassR M))) (cornerPassC M)) (cornerBend M k r) := by
  obtain ⟨hmagic, -, -, -, -⟩ := cornerPassR_laws M
  exact bendMat_commutes (cup_transparent_mate_left hmagic) (cornerGlue_commutes M k r hfin hk)

omit hfin in
/-- **The contraction identity at `S = V`, `S' = Vᵛ`**: `ε_{V,Vᵛ} (Θ ⊗ Θ) = Θ ((1 ⊗ Φ) ⊗ 1) R`. -/
theorem hostProd_gluing :
    hostProd M k r * (gluingFront M k r false [] ⊗ₖ gluingFront M k r false []) =
      gluingFront M k r false [] * ((((1 : Matrix (ListTupC M k × strType q [true]) (ListTupC M k × strType q [true]) ℂ) ⊗ₖ
        middleMap M k r) ⊗ₖ (1 : Matrix (ListTupC M k × strType q [false]) (ListTupC M k × strType q [false]) ℂ)) *
          regroupChain) := by
  have h := capConcat_gluing M k r [] true false []
  unfold midMap at h
  rw [midRegroup_eq_chain] at h
  rw [← capConcat_hostProd]
  exact h

omit hfin in
theorem hostGlue_middle :
    gluingFront M k r false [] * (((1 : Matrix (ListTupC M k × strType q [true]) (ListTupC M k × strType q [true]) ℂ) ⊗ₖ
        middleMap M k r) ⊗ₖ (1 : Matrix (ListTupC M k × strType q [false]) (ListTupC M k × strType q [false]) ℂ)) =
      hostProd M k r * (gluingFront M k r false [] ⊗ₖ gluingFront M k r false []) * (regroupChain)ᴴ := by
  rw [hostProd_gluing, Matrix.mul_assoc, Matrix.mul_assoc, (regroupChain_unitary).2, Matrix.mul_one]

/-- **The middle map `Φ` commutes with the passages** (the composition and the pairing of (8a)). -/
theorem middleMap_commutes (hk : 0 < k) :
    CommutesPass (successiveCarrierPassage (transferPassC M k r) (successiveCarrierPassage (stringPassColumn M k r [false])
      (successiveCarrierPassage (stringPassColumn M k r [true]) (transferPassC M k r))))
      (transferPassC M k r) (middleMap M k r) := by
  set cJ := transferPassC M k r
  set ct := stringPassColumn M k r [true]
  set cf := stringPassColumn M k r [false]
  set csrc := successiveCarrierPassage cJ (successiveCarrierPassage cf (successiveCarrierPassage ct cJ))
  set mm := middleMap M k r
  -- the corner reading after the middle map
  have hG : cornerGlue M k r * (((1 : Matrix T' T' ℂ) ⊗ₖ mm) ⊗ₖ (1 : Matrix T' T' ℂ)) =
      (hostStrChartC M k r)ᴴ * hostProd M k r * (gluingFront M k r false [] ⊗ₖ gluingFront M k r false []) *
        (regroupChain)ᴴ * ((cornerInsT M k r ⊗ₖ (1 : Matrix (JW × ((ListTupC M k × strType q [false]) ×
          ((ListTupC M k × strType q [true]) × JW))) (JW × ((ListTupC M k × strType q [false]) ×
          ((ListTupC M k × strType q [true]) × JW))) ℂ)) ⊗ₖ cornerInsF M k r) := by
    have e1 : ((cornerInsT M k r ⊗ₖ (1 : Matrix JW JW ℂ)) ⊗ₖ cornerInsF M k r) *
        (((1 : Matrix T' T' ℂ) ⊗ₖ mm) ⊗ₖ (1 : Matrix T' T' ℂ)) =
        (((1 : Matrix (ListTupC M k × strType q [true]) (ListTupC M k × strType q [true]) ℂ) ⊗ₖ mm) ⊗ₖ
          (1 : Matrix (ListTupC M k × strType q [false]) (ListTupC M k × strType q [false]) ℂ)) *
        ((cornerInsT M k r ⊗ₖ (1 : Matrix (JW × ((ListTupC M k × strType q [false]) ×
          ((ListTupC M k × strType q [true]) × JW))) (JW × ((ListTupC M k × strType q [false]) ×
          ((ListTupC M k × strType q [true]) × JW))) ℂ)) ⊗ₖ cornerInsF M k r) := by
      simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    unfold cornerGlue
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ (gluingFront M k r false []), hostGlue_middle]
    simp only [Matrix.mul_assoc]
  have hF : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (cornerPassC M) csrc) mateC)
      (listPass (OF) (listL k) (hostZPassR M)) (cornerGlue M k r * (((1 : Matrix T' T' ℂ) ⊗ₖ mm) ⊗ₖ
        (1 : Matrix T' T' ℂ))) := by
    rw [hG]
    have a := ((cornerInsT_commutes M k r).passKron (CommutesPass.passOne (cX := csrc))).passKron
      (cornerInsF_commutes M k r)
    have b := (regroupChain_commutes ct cJ cf ct cf).adjoint_of_unitary regroupChain_unitary.1 regroupChain_unitary.2
    have c := (gluingFront_commutes M k r hfin hk false []).passKron (gluingFront_commutes M k r hfin hk false [])
    have d := hostProd_passes M k r hfin hk
    have e := hostChartAdj_commutes M k r hfin hk
    have h := (((a.passComp b).passComp c).passComp d).passComp e
    simpa only [Matrix.mul_assoc] using h
  have hB : CommutesPass csrc (successiveCarrierPassage (successiveCarrierPassage mateC
      (listPass (OF) (listL k) (hostZPassR M))) (cornerPassC M)) (cornerBend M k r * mm) := by
    obtain ⟨hmagic, -, -, -, -⟩ := cornerPassR_laws M
    rw [cornerBend, ← bendMat_mul]
    exact bendMat_commutes (cup_transparent_mate_left hmagic) hF
  have hI : CommutesPass csrc (transferAmbPassC M k) (transferIotaVC M k r * mm) := by
    rw [iotaV_eq_bend, Matrix.mul_assoc]
    exact hB.passComp (regroupV_commutes M k r hfin)
  have hIa : CommutesPass (transferAmbPassC M k) cJ (transferIotaVC M k r)ᴴ := by
    have h := (transferThetaC_data M k r).commutes (transfer_range_stepC M k r hfin)
    rw [← transferPassC_eq_thetaPass] at h
    exact h
  have hκ : (transferScaleC (pair := pair) (q := q)) ^ 2 ≠ 0 := pow_ne_zero 2 (transferScale_ne_zeroC (pair := pair) (q := q))
  have hmm : mm = ((transferScaleC (pair := pair) (q := q)) ^ 2)⁻¹ • ((transferIotaVC M k r)ᴴ * (transferIotaVC M k r * mm)) := by
    rw [← Matrix.mul_assoc, iotaV_isometryC, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hκ, one_smul]
    change mm = transferProjC M k r * (transferProjC M k r * ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ
      contrMid (q := q)) * concatMid M k * cutMid M k r)
    simp only [← Matrix.mul_assoc, transferProj_idemC]
    rfl
  rw [hmm]
  exact (hI.passComp hIa).passSmul _

end SymPlGH.Paper.Section15Steps.Corner
