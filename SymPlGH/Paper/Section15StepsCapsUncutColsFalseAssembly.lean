module

public import SymPlGH.Paper.Section15StepsCapsUncutColsFalseIdentity
public import SymPlGH.Paper.Section15StepsCapsUncutColsFalseValue

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the uncut cap of `Vᵛ V` commutes with the passages

By (15.uncutcap) the uncut cap of `Vᵛ V` read through the gluing map `Θ_{S Vᵛ, V S'}` is `ε_{S,S'}` after the action
of `A^p` on the first letter by the product `m_J` of the transfer wire. The contraction `ε` (8a), the action (7g (ii))
and `m_J` commute with the passages, and the gluing map is onto, so the uncut cap commutes with the passages.

* `eq_of_tripleTests`, `uncutCapFalse_gluing`: (15.uncutcap) as matrices;
* `mJv_eq_smul`, `mJv_commutes`: the product `m_J` read through the class averages;
* `actFirst_commutes`: the action of `A^p` on the first letter commutes with the passages;
* `stringPass_uncutCapFalse`: **the uncut cap of `Vᵛ V` commutes with the passages through the mirror strings**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Tests

variable {A₁ A₂ B₁ B₂ B₃ K₁ K₂ K₃ L₁ L₂ L₃ Tt : Type} [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
  [Fintype B₃] [DecidableEq B₃] [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂] [Fintype K₃]
  [DecidableEq K₃] [Fintype L₁] [DecidableEq L₁] [Fintype L₂] [DecidableEq L₂] [Fintype L₃] [DecidableEq L₃]
  [Fintype Tt] [DecidableEq Tt]

/-- **Matrices agreeing on the tensor vectors through three coisometries of pairs agree.** -/
theorem eq_of_tripleTests (e₁ : Matrix B₁ (K₁ × L₁) ℂ) (he₁ : e₁ * e₁ᴴ = 1) (e₂ : Matrix B₂ (K₂ × L₂) ℂ)
    (he₂ : e₂ * e₂ᴴ = 1) (e₃ : Matrix B₃ (K₃ × L₃) ℂ) (he₃ : e₃ * e₃ᴴ = 1) {A B : Matrix Tt ((B₁ × B₂) × B₃) ℂ}
    (h : ∀ (a₁ : K₁) (b₁ : L₁) (a₂ : K₂) (b₂ : L₂) (a₃ : K₃) (b₃ : L₃),
      A *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec
          (e₁ *ᵥ Evaluation.Frames.tensorVec (Pi.single a₁ 1) (Pi.single b₁ 1))
          (e₂ *ᵥ Evaluation.Frames.tensorVec (Pi.single a₂ 1) (Pi.single b₂ 1)))
          (e₃ *ᵥ Evaluation.Frames.tensorVec (Pi.single a₃ 1) (Pi.single b₃ 1)) =
        B *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec
          (e₁ *ᵥ Evaluation.Frames.tensorVec (Pi.single a₁ 1) (Pi.single b₁ 1))
          (e₂ *ᵥ Evaluation.Frames.tensorVec (Pi.single a₂ 1) (Pi.single b₂ 1)))
          (e₃ *ᵥ Evaluation.Frames.tensorVec (Pi.single a₃ 1) (Pi.single b₃ 1))) :
    A = B := by
  set Sp : Matrix ((B₁ × B₂) × B₃) (((K₁ × L₁) × (K₂ × L₂)) × (K₃ × L₃)) ℂ := (e₁ ⊗ₖ e₂) ⊗ₖ e₃ with hSp
  have hco : Sp * Spᴴ = 1 := by
    simp only [hSp, conjTranspose_kronecker, ← mul_kronecker_mul, he₁, he₂, he₃, Matrix.one_kronecker_one]
  refine eq_of_mul_coiso hco (Matrix.ext_of_mulVec_single fun i => ?_)
  obtain ⟨⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩, ⟨a₃, b₃⟩⟩ := i
  simp only [single_pair_tensorVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSp]
  simp only [kronecker_mulVec_tensorVec']
  exact h a₁ b₁ a₂ b₂ a₃ b₃

end Tests

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k
local notation "T'" => pair.leftSupport
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)

/-- **(15.uncutcap)**: `cap Θ_{S Vᵛ, V S'} = ε_{S,S'} (1 ⊗ A^p) (1 ⊗ m_J ⊗ 1)`, regrouped. -/
theorem uncutCapFalse_gluing (S₁ S₂ : List Bool) :
    capFalseMat M k r S₁ S₂ * gluingCapF M k r S₁ S₂ = uncutCapFalseRight M k r S₁ S₂ := by
  refine eq_of_tripleTests (strConcat (KK) (listL k) S₁ [false])
    (strConcatTo_coisometry (KK) (listL k) S₁ [false] (S₁ ++ [false]) rfl) εA (concatGen_coisometry (listL k) M.AR)
    (strConcat (KK) (listL k) [true] S₂) (strConcatTo_coisometry (KK) (listL k) [true] S₂ ([true] ++ S₂) rfl)
    fun a₁ b₁ a₂ b₂ a₃ b₃ => ?_
  rw [← Matrix.mulVec_mulVec]
  exact uncutCapFalse_gluing_tv M k r S₁ S₂ _ _ _ _ _ _

theorem mJv_mulVec_apply (x : NN × (Fin q × Fin q) → ℂ) (g : NN) (φ : T') :
    (mJv M k r *ᵥ x) (g, φ) =
      lamRColumn pair * ∑ y : Fin q, (if (charts.left.row y).2 = φ then 1 else 0) * (transferProjC M k r *ᵥ x) (g, (y, y)) := by
  rw [mJv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, one_kron_mulVec_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [one_kron_mulVec_apply']
  simp only [copyAdj_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [classAvg, Matrix.of_apply]
  split_ifs <;> ring

/-- **`m_J` read through the class averages is a multiple of `m_J`.** -/
theorem mJv_eq_smul : mJv M k r = (lamRColumn pair * (mJConst pair)⁻¹) • mJCoord M k r := by
  have hc := mJConst_ne_zero M
  refine Matrix.ext_of_mulVec_single fun x => ?_
  funext ⟨g, φ⟩
  rw [mJv_mulVec_apply, Matrix.smul_mulVec, Pi.smul_apply, mJCoord_mulVec_apply, smul_eq_mul]
  field_simp

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))

include hfin in
/-- **The product `m_J`, read through the class averages, commutes with the passages.** -/
theorem mJv_commutes :
    CommutesPass (transferPassC M k r) (listPass (OF) (listL k) (fineSelfR M)) (mJv M k r) := by
  rw [mJv_eq_smul]
  exact (mJCoord_commutes M k r hfin).passSmul _

include hfin in
/-- **The action of `A^p` on the first letter commutes with the passages** (7g (ii)). -/
theorem actFirst_commutes (hk : 0 < k) (b : Bool) (S : List Bool) :
    CommutesPass (successiveCarrierPassage (listPass (OF) (listL k) (fineSelfR M)) (stringPassColumn M k r (b :: S)))
      (stringPassColumn M k r (b :: S)) (actFirst M k b S) := by
  have ha := (commutesPass_assoc (coordinateCodeExchange (D := T') (X := NN)) (fineSelfR M)
    (stringPassColumn M k r (b :: S))).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have hf : CommutesPass (successiveCarrierPassage (fineSelfR M) (stringPassColumn M k r (b :: S)))
      (stringPassColumn M k r (b :: S)) (firstLetterActionC M k b S) :=
    (stringPassAux_lawsColumn M k r hfin hk S b).first
  have h1 := (CommutesPass.passOne (cX := coordinateCodeExchange (D := T') (X := NN))).passKron hf
  have h2 := commutesPass_leftAct_exchange (stringPassColumn M k r (b :: S))
    (fun η a b' => (stringPass_actionsColumn M k r hfin hk (b :: S) η a b').1)
  have h := (ha.passComp h1).passComp h2
  unfold actFirst listPass
  simpa only [Matrix.mul_assoc] using h

local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass

include hfin in
/-- **The gluing map onto `S Vᵛ V S'` commutes with the passages.** -/
theorem gluingCapF_commutes (hk : 0 < k) (S₁ S₂ : List Bool) :
    CommutesPass (successiveCarrierPassage
        (successiveCarrierPassage (stringPassColumn M k r (S₁ ++ [false])) (transferPassC M k r))
        (stringPassColumn M k r (true :: S₂)))
      (stringPassColumn M k r (S₁ ++ (false :: true :: S₂))) (gluingCapF M k r S₁ S₂) := by
  have h1 : CommutesPass (successiveCarrierPassage
        (successiveCarrierPassage (stringPassColumn M k r (S₁ ++ [false])) (transferPassC M k r))
        (stringPassColumn M k r (true :: S₂)))
      (stringPassColumn M k r ((S₁ ++ [false]) ++ (true :: S₂))) (gluingC M k r S₁ false true S₂) :=
    stringPass_gluingColumn M k r hfin hk S₁ false true S₂
  exact h1.passComp (castStr_commutes M k r (append_cap_junction S₁ S₂))

/-- **The gluing map onto `S Vᵛ V S'` is onto**: `G G^* = λ² R`. -/
theorem gluingCapF_coGram (S₁ S₂ : List Bool) :
    gluingCapF M k r S₁ S₂ * (gluingCapF M k r S₁ S₂)ᴴ =
      lamRColumn pair ^ 2 • returning (KK) (listL k) pR (S₁ ++ (false :: true :: S₂)) := by
  rw [gluingCapF, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (gluingC M k r S₁ false true S₂),
    gluing_coGramColumn, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← returning_castStr,
    Matrix.mul_assoc, castStr_coiso, Matrix.mul_one]

include hfin in
/-- **The uncut cap of `Vᵛ V` commutes with the passages through the mirror strings** (10h at one number), for
nonempty strings `S`, `S'`. -/
theorem stringPass_uncutCapFalse (hk : 0 < k) (S₁ S₂ : List Bool) (h₁ : S₁ ≠ []) (h₂ : S₂ ≠ []) :
    CommutesPass (stringPassColumn M k r (S₁ ++ (false :: true :: S₂))) (stringPassColumn M k r (S₁ ++ S₂))
      (capFalseMat M k r S₁ S₂) := by
  set cA := successiveCarrierPassage
    (successiveCarrierPassage (stringPassColumn M k r (S₁ ++ [false])) (transferPassC M k r))
    (stringPassColumn M k r (true :: S₂)) with hcA
  set R₁ := returning (KK) (listL k) pR (S₁ ++ (false :: true :: S₂)) with hR₁
  have hG := gluingCapF_commutes M k r hfin hk S₁ S₂
  have hm := ((CommutesPass.passOne (cX := stringPassColumn M k r (S₁ ++ [false]))).passKron
    (mJv_commutes M k r hfin)).passKron (CommutesPass.passOne (cX := stringPassColumn M k r (true :: S₂)))
  have hassoc := (commutesPass_assoc (stringPassColumn M k r (S₁ ++ [false])) (listPass (OF) (listL k) (fineSelfR M))
    (stringPassColumn M k r (true :: S₂))).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2
  have hact := (CommutesPass.passOne (cX := stringPassColumn M k r (S₁ ++ [false]))).passKron
    (actFirst_commutes M k r hfin hk true S₂)
  have hε : CommutesPass (successiveCarrierPassage (stringPassColumn M k r (S₁ ++ [false]))
      (stringPassColumn M k r (true :: S₂))) (stringPassColumn M k r (S₁ ++ S₂))
      (capConcatTo M (KK) (listL k) pR S₁ S₂ (S₁ ++ S₂) rfl) :=
    (passesHostMap_iff_commutesPass _ _ _ _).1 (stringPass_capConcatColumn M k r hfin hk S₁ S₂ (S₁ ++ S₂) rfl h₁ h₂)
  have hfT : CommutesPass cA (stringPassColumn M k r (S₁ ++ S₂)) (capFalseMat M k r S₁ S₂ * gluingCapF M k r S₁ S₂) := by
    rw [uncutCapFalse_gluing, uncutCapFalseRight]
    have h := ((hm.passComp hassoc).passComp hact).passComp hε
    simpa only [Matrix.mul_assoc] using h
  have hκ : lamRColumn pair ^ 2 ≠ 0 := pow_ne_zero 2 (lamR_ne_zeroColumn (pair := pair))
  have hf : capFalseMat M k r S₁ S₂ * R₁ = capFalseMat M k r S₁ S₂ := by
    rw [capFalseMat, Matrix.mul_assoc]
    erw [returning_idem _ _ _ _ (pR_idemColumn M k r)]
  have hc : stringPassColumn M k r (S₁ ++ (false :: true :: S₂)) * ((1 : Matrix T' T' ℂ) ⊗ₖ R₁) =
      stringPassColumn M k r (S₁ ++ (false :: true :: S₂)) :=
    mul_oneKron_of_blocks fun x e =>
      ((stringPass_onRangeColumn M k r hfin hk (S₁ ++ (false :: true :: S₂))).2.2.1 x e).1
  exact commutesPass_of_mul_onto hκ hG hfT (gluingCapF_coGram M k r S₁ S₂) hf hc

end SymPlGH.Paper.Section15Steps.Corner
