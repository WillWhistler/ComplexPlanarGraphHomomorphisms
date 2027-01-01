module

public import SymPlGH.Paper.Section15PiecesProjRealisable
public import SymPlGH.Paper.Section15PiecesLabelsPartC
public import SymPlGH.Paper.Section15PiecesCentreAct
public import SymPlGH.Paper.Section15LiftedMapsRealisable
public import SymPlGH.Paper.Section15ConjLiftedMapsRealisable
public import SymPlGH.Paper.Section15BundlesPaidCharts

/-!
# The projections of the numbered labels of the grades and of the centre are realisable

At the family of Lemma 15.67(a) with one numbering `𝒩` adjoined, the grades of the two sides and the centre act on the
doubled wire `Vᵛ V` through the action `υ_J` of the bundle of `J`, read through the lifts `f^♮` of evaluation at the
neutral label and of the left insertion of the centre (Lemma 15.17(a)). The projection of a numbered label of either
on `𝒩 ⊗ Vᵛ V` is realisable in the sense of Lemma 13.restriction, as for the labels of `J`: the action read through a
lift is realisable, since the lift of a map of `𝔉₀` (with the conjugate passages) read through the realisations is (Lemma 15.46), and the bimodule
extension of the opened projection built with lists restricts to the projection.

* `partCLift_realisable`: **the lift of a map of `𝔉₀` between two bundles of the family is realisable** from the code
  of the one to the code of the other, up to a nonzero scalar;
* `partCActionThrough_realisable`: the action `υ_J` read through such a lift is realisable;
* `actionOpenedProj_realisable`: **the projection of a numbered label of a sort acting on the doubled wire by a
  realisable action whose labels project is realisable**;
* `Lemma1517Stubs.gradeNumberedLabelProj_realisable`, `Lemma1517Stubs.centreLabelProj_realisable`: the numbered
  projections of the grades and of the centre.

Paper: Lemma 15.17(a); Lemmas 15.46, 15.57, 15.67, 15.68; Lemma 13.restriction.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart orderedProductChart_isometry)
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- An action read through a map of codes is the action after the map beside the carrier. -/
theorem actionThrough_eq_mul_kron {Y : Type} [Fintype Y] [DecidableEq Y] {K K' : FrobCode} (f : Matrix K'.H K.H ℂ)
    (ρ' : Matrix Y (K'.H × Y) ℂ) : actionThrough f ρ' = ρ' * (f ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  ext y ⟨h, z⟩
  simp only [actionThrough, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

section Family

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Wp" => partCFamily M xfer roots conj keep positive d hpc

local notation "Ls" => KindCharts.legString (shoreKindCharts M)

local notation "Str" => strType q [false, true]

/-- **The lift of a map of `𝔉₀` between two bundles of the family is realisable** (Lemma 15.46), up to a nonzero
scalar, from the code of the one to the code of the other at the placement of the family: read through the normalized
realisations it is a nonzero multiple of the realised lift `ρ_{X'} f^♮ ρ_X^*`, and the codes pass to the normalized
charts by the paid scales of their products. -/
theorem partCLift_realisable (j j' : PartCIndex) {f : Matrix ((Wp) j').B.X.Xo ((Wp) j).B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0MapC ((Wp) j).B.X ((Wp) j').B.X (c • f))
    (fl : Matrix ((Wp) j').code.H ((Wp) j).code.H ℂ) (hfl : IsLiftOf ((Wp) j).B.base ((Wp) j').B.base f fl) :
    ∃ c : ℂ, c ≠ 0 ∧ (codeWC M xfer roots conj keep positive d lxfer hpc hper (Sum.inr j)).Realisable
      (codeWC M xfer roots conj keep positive d lxfer hpc hper (Sum.inr j')) (c • fl) := by
  obtain ⟨c, hc, hF⟩ := hf
  set B := ((Wp) j).B with hBdef
  set B' := ((Wp) j').B with hB'def
  have hre := liftedMap_realised_realisableC M xfer roots conj keep d positive bundleSort hpc B.X B'.X B.base B'.base
    hF (c • fl) (hfl.smul' M c)
  have hb := hre.bank (bundleAmb_fits M (wordLen B.X.word)) (bundleAmb_fits M (wordLen B'.X.word))
  set s : ℂ := ((Real.sqrt (bundleNu M B) : ℝ) : ℂ) with hsdef
  set s' : ℂ := ((Real.sqrt (bundleNu M B') : ℝ) : ℂ) with hs'def
  have hs : s ≠ 0 := sqrtNu_ne M B
  have hs' : s' ≠ 0 := sqrtNu_ne M B'
  have hmid : (bundleNormWC M xfer roots conj keep positive d B).Realisable
      (bundleNormWC M xfer roots conj keep positive d B') ((c * (s * s')) • fl) := by
    refine WordChart.realisable_of_bank (bundleNormWC_fits M xfer roots conj keep positive d B)
      (bundleNormWC_fits M xfer roots conj keep positive d B') ?_
    rw [bundleNormWC_chartOn, bundleNormWC_chartOn]
    apply bank_of_sandwich
    convert hb using 1
    unfold bundleNormReal
    rw [Matrix.conjTranspose_smul, star_sqrtNu_inv]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← hsdef, ← hs'def]
    congr 1
    field_simp
  have h1 := codeWC_bundleWC M xfer roots conj keep positive d lxfer hpc hper j
  have h2 := (codeWC_bundleWC M xfer roots conj keep positive d lxfer hpc hper j').adjoint C conj keep
  set bs := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep j with hbs
  set bs' := (bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale C conj keep j' with hbs'
  have tot := (h1.comp hmid).comp h2
  refine ⟨star bs' * (c * (s * s')) * bs, ?_, tot.of_eq ?_⟩
  · exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr
      ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep j'))
      (mul_ne_zero hc (mul_ne_zero hs hs')))
      ((bundlePaidCodes M xfer roots conj keep positive d hpc lxfer hper).mulScale_ne C conj keep j)
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, smul_smul]
    congr 1
    ring

/-- **The action `υ_J` read through the lift of a map of `𝔉₀` into `J` is realisable** from the code of the bundle
beside the doubled wire, up to a nonzero scalar: `ρ = υ_J (f^♮ ⊗ 1)`. -/
theorem partCActionThrough_realisable (j : PartCIndex)
    {f : Matrix ((Wp) (Sum.inr (Sum.inr true))).B.X.Xo ((Wp) j).B.X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0MapC ((Wp) j).B.X ((Wp) (Sum.inr (Sum.inr true))).B.X (c • f))
    (fl : Matrix ((Wp) (Sum.inr (Sum.inr true))).code.H ((Wp) j).code.H ℂ)
    (hfl : IsLiftOf ((Wp) j).B.base ((Wp) (Sum.inr (Sum.inr true))).B.base f fl) :
    ∃ c : ℂ, c ≠ 0 ∧ ((codeWC M xfer roots conj keep positive d lxfer hpc hper (Sum.inr j)).tensor
      (Ls [false, true])).Realisable (Ls [false, true])
      (c • actionThrough (K := ((Wp) j).code) (K' := ((Wp) (Sum.inr (Sum.inr true))).code) fl
        (labelAction M xfer roots conj keep positive d lxfer hpc)) := by
  obtain ⟨c₁, hc₁, h₁⟩ := partCLift_realisable M xfer roots conj keep positive d lxfer hpc hper j
    (Sum.inr (Sum.inr true)) hf fl hfl
  obtain ⟨c₂, hc₂, h₂⟩ := labelAction_realisable M xfer roots conj keep positive d lxfer hpc hper
  have h := (h₁.tensor (legString_wire (M := M) C positive [false, true])).comp h₂
  refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, h.of_eq ?_⟩
  rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, smul_smul, actionThrough_eq_mul_kron, mul_comm c₁ c₂]

variable (Cs : (Fp).Coords)

/-- **The opened projection built with lists of a realisable action is realisable**, up to a nonzero scalar: the
adjoint of the full merge of the place, the regrouping, and the action beside the frame word. -/
theorem actionListOpenedProj_realisable (s : Bool ⊕ PartCIndex) {ρ : Matrix Str (((Fp).code s).H × Str) ℂ}
    (hρ : ∃ c : ℂ, c ≠ 0 ∧ ((codeWC M xfer roots conj keep positive d lxfer hpc hper s).tensor
      (Ls [false, true])).Realisable (Ls [false, true]) (c • ρ))
    (x : Cs.X s) : ∃ c : ℂ, c ≠ 0 ∧
    ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls [false, true])).Realisable
      ((frameWC M xfer roots conj keep positive d lxfer hpc hper Cs).tensor (Ls [false, true]))
      (c • Cs.listOpenedProj s ρ x) := by
  obtain ⟨c, hc, hυ⟩ := hρ
  have hF := frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs
  have hLs := legString_wire (M := M) C positive [false, true]
  have hβ := (fullMerge_realisable M xfer roots conj keep positive d lxfer hpc hper Cs s x).adjoint C conj keep
  have t1 := hβ.tensor hLs
  have t2 := WordChart.Realisable.assocR hF (codeWC_wire M xfer roots conj keep positive d lxfer hpc hper s) hLs
  have t3 := hF.tensor hυ
  refine ⟨c, hc, ((t1.comp t2).comp t3).of_eq ?_⟩
  rw [FrobCodeFamily.Coords.listOpenedProj_eq_comp, Matrix.kronecker_smul, Matrix.smul_mul]
  simp only [FrobCodeFamily.Coords.fullMerge, Matrix.mul_assoc]

variable {Cs} {k : ℕ} (R : Cs.FrameResolution k)

set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => Cs.framePass (doubledCarrier M xfer roots conj keep positive d lxfer hpc)

/-- **The averaged opened projection built with lists restricts to the opened projection**, for an action whose
numbered labels act by projections commuting with the two actions of `𝒩`. -/
theorem actionListRep_restrict (s : Bool ⊕ PartCIndex) {ρ : Matrix Str (((Fp).code s).H × Str) ℂ}
    (hLP : SymPlGH.Paper.Section15.LabelProjections R s ρ (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (x : Cs.X s) :
    (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * fullRepOp Cs.fullMul cP (Cs.listOpenedProj s ρ x) *
      (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) = R.openedProj s ρ x := by
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  have hMJ : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * Cs.listOpenedProj s ρ x =
      R.openedProj s ρ x * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
    have e := R.openedProj_eq_restrict s ρ x
    have k1 : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * ((R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) * R.openedProj s ρ x *
          (R.ι ⊗ₖ (1 : Matrix Str Str ℂ))ᴴ) = R.openedProj s ρ x * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, R.iso, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
    have k2 : (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) *
        Cs.listOpenedProj s ρ x) = (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) * Cs.listOpenedProj s ρ x := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, R.iso, Matrix.one_mul, Matrix.one_mul]
    rw [← k2, ← e]
    exact k1
  have hJL : ∀ a, (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Str Str ℂ)) * R.openedProj s ρ x =
      R.openedProj s ρ x * (basisLeftMul (Cs.compMul R.ι) a ⊗ₖ (1 : Matrix Str Str ℂ)) := by
    intro a
    have h := hLP.2.2.2.1 x (Pi.single a 1)
    have e : leftMulM R.toSlotFrame.mul (Pi.single a 1) = basisLeftMul (Cs.compMul R.ι) a := by
      ext i b
      simp [leftMulM, basisLeftMul, Pi.single_apply]
      rfl
    rw [e] at h
    exact h
  have hJR : ∀ a, R.openedProj s ρ x * basisRightAct (Cs.compMul R.ι) (R.carrierPass V) a =
      basisRightAct (Cs.compMul R.ι) (R.carrierPass V) a * R.openedProj s ρ x :=
    comm_basisRightAct_of_through (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2
      (fun y' v x' y'' y => R.carrierPass_mul V y' v x' y y'') (hLP.2.2.2.2 x)
  exact fullRepOp_restrict Cs.fullMul R.iso (fullMul_compress M xfer roots conj keep positive d lxfer hpc R)
    R.toResolvedFrame.special (R.framePass_range V) (R.carrierPass_unitary V).1 (R.carrierPass_unitary V).2 hMJ hJL hJR

/-- **The projection of a numbered label of a sort acting on the doubled wire is realisable** (Lemma 15.17(a),
Lemma 13.restriction), for a realisable action whose numbered labels act by projections commuting with the two actions
of `𝒩`: the restriction of the averaged projection built with lists, at the frame word of the family with the doubled
wire appended, commuting with `p ⊗ 1` and with both actions of the list algebra. -/
theorem actionOpenedProj_realisable (s : Bool ⊕ PartCIndex) {ρ : Matrix Str (((Fp).code s).H × Str) ℂ}
    (hLP : SymPlGH.Paper.Section15.LabelProjections R s ρ (doubledCarrier M xfer roots conj keep positive d lxfer hpc))
    (hρ : ∃ c : ℂ, c ≠ 0 ∧ ((codeWC M xfer roots conj keep positive d lxfer hpc hper s).tensor
      (Ls [false, true])).Realisable (Ls [false, true]) (c • ρ))
    (x : Cs.X s) :
    DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R (R.openedProj s ρ x) := by
  have hc := framePass_doubled_realisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs)
  set V := doubledCarrier M xfer roots conj keep positive d lxfer hpc
  set F := fullRepOp Cs.fullMul cP (Cs.listOpenedProj s ρ x) with hF
  have hassoc := assoc_apply_of_laws Cs.fullMul_laws
  have hfrob := frobenius_apply_of_laws Cs.fullMul_laws
  have cu := (V.cable_unitary Cs.frameWord).1
  have cu' := (V.cable_unitary Cs.frameWord).2
  have pm := framePass_passMul M xfer roots conj keep positive d lxfer hpc (Cs := Cs)
  have hproj : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F = F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) :=
    fullRepOp_comm_proj Cs.fullMul R.fullMul_mul_range_kronecker_one _
  have hres := actionListRep_restrict M xfer roots conj keep positive d lxfer hpc R s hLP x
  obtain ⟨c, hc0, hE⟩ := actionListOpenedProj_realisable M xfer roots conj keep positive d lxfer hpc hper Cs s hρ x
  refine ⟨F, hproj.symm, ?_, ⟨c, hc0, ?_⟩, ?_, ?_⟩
  · have kP : (R.ι ⊗ₖ (1 : Matrix Str Str ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Str Str ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ) := by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have kPP : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) =
        (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, isoProj_idem R.iso]
    rw [← hres, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    calc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F
        = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * (((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F) := by
          rw [← Matrix.mul_assoc, kPP]
      _ = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) * F * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) := by
          rw [Matrix.mul_assoc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Str Str ℂ)) F, ← hproj]
      _ = _ := by rw [← kP]; simp only [Matrix.mul_assoc]; rfl
  · rw [hF, ← fullRepOp_smul]
    exact fullRepOp_realisable C conj keep (frameWC_wire M xfer roots conj keep positive d lxfer hpc hper Cs)
      (legString_wire (M := M) C positive [false, true])
      (fullMul_realisable M xfer roots conj keep positive d lxfer hpc hper (Cs := Cs)) hc hE
  · exact comm_leftMulM_of_basis Cs.fullMul fun a => fullRepOp_comm_left Cs.fullMul hassoc hfrob _ a
  · intro z
    exact comm_rightAct_of_basis Cs.fullMul cP
      (fun a => fullRepOp_comm_right Cs.fullMul hassoc hfrob cu cu' (fun y' v x' y'' y => pm y' v x' y'' y) _ a) z

end Family

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Paper.Section15Steps.Lemma1517Stubs

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Paper.Section15Steps
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Printed

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "υJ" => (labelAction M xfer roots conj keep positive d lxfer hpc :
  Matrix (strType q [false, true]) ((pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.H ×
    strType q [false, true]) ℂ)

/-- **The projections of the numbered grade labels are realisable** (Lemma 15.17(a)), the grades acting through the
lift of evaluation at the neutral label into `J`. -/
theorem gradeNumberedLabelProj_realisable (b : Bool) {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (x : Cs.X (Sum.inr (Sum.inl b))) :
    DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (R.openedProj (Sum.inr (Sum.inl b))
        (actionThrough (K := (gradeLabelWithProduct M xfer roots conj keep positive d hpc b).code)
          (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
          (gradeJLift M xfer roots conj keep positive d hpc b) υJ) x) :=
  actionOpenedProj_realisable M xfer roots conj keep positive d lxfer hpc hper R (Sum.inr (Sum.inl b))
    ((partC_labels_project M xfer roots conj keep positive d hpc lxfer
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
      (labelAction_placeAction M xfer roots conj keep positive d lxfer hpc)
      (labelAction_natural_all M xfer roots conj keep positive d lxfer hpc) Cs R).2 b)
    (partCActionThrough_realisable M xfer roots conj keep positive d lxfer hpc hper (Sum.inl b)
      (let ⟨c, hc, h⟩ := gradeMap_F0 M xfer roots conj keep positive d hpc b
        (pairLoopsWithProduct M xfer roots conj keep positive d hpc true); ⟨c, hc, F0MapC.ofF0Map h⟩)
      (gradeJLift M xfer roots conj keep positive d hpc b) (gradeJLift_isLift M xfer roots conj keep positive d hpc b))
    x

/-- **The projections of the numbered labels of the centre are realisable** (Lemma 15.17(a)), the centre acting
through the lift of its insertion into `J`. -/
theorem centreLabelProj_realisable {Cs : (Fp).Coords} {k : ℕ} (R : Cs.FrameResolution k)
    (x : Cs.X (Sum.inr (Sum.inr (Sum.inl ())))) :
    DoubledNumberingRealisable M xfer roots conj keep positive d lxfer hpc hper R
      (R.openedProj (Sum.inr (Sum.inr (Sum.inl ())))
        (actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
          (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
          (centreJLift M xfer roots conj keep positive d hpc) υJ) x) :=
  actionOpenedProj_realisable M xfer roots conj keep positive d lxfer hpc hper R (Sum.inr (Sum.inr (Sum.inl ())))
    (partC_centre_project M xfer roots conj keep positive d hpc lxfer
      (doubledCarrier M xfer roots conj keep positive d lxfer hpc)
      (labelAction_placeAction M xfer roots conj keep positive d lxfer hpc)
      (labelAction_natural_all M xfer roots conj keep positive d lxfer hpc) Cs R).2
    (partCActionThrough_realisable M xfer roots conj keep positive d lxfer hpc hper (Sum.inr (Sum.inl ()))
      (let ⟨c, hc, h⟩ := centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
        (positive := positive) (d := d) (hpc := hpc); ⟨c, hc, F0MapC.ofF0Map h⟩)
      (centreJLift M xfer roots conj keep positive d hpc) (centreJLift_isLift M xfer roots conj keep positive d hpc))
    x

end Printed

end SymPlGH.Paper.Section15Steps.Lemma1517Stubs
