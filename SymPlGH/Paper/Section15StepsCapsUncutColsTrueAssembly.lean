module

public import SymPlGH.Paper.Section15StepsCapsUncutColsTrueMirror
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnIdentity
public import SymPlGH.Paper.Section15StepsLiftsContractionRowsStrip
public import SymPlGH.Paper.Section15StepsLiftsContractionRowsHost

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the uncut cap of `V Vᵛ` commutes with the passages

For mirror strings `S = S₀ a`, `S' = a' S₃` the uncut cap of `V Vᵛ` read through the gluing `G` of `S`, the transfer
wire, the host, the transfer wire and `S'` is `c⁻¹ Θ_{S,S'} (1 ⊗ Ψ ⊗ 1)`. Both `G` and `Θ_{S,S'} (1 ⊗ Ψ ⊗ 1)` commute
with the passages and `G G^* = λ⁴ R`, so the uncut cap commutes with the passages.

* `eq_of_capTests`: matrices agreeing on the tensor vectors through `ε_A` in both transfer wires agree;
* `uncutCapTrue_glued`: `c (1 ⊗ cap) G = Θ_{S,S'} (1 ⊗ Ψ ⊗ 1)`;
* `gluedTrue_commutes`, `midTrue_commutes`, `gluedTrue_coGram`;
* `stringPass_uncutCapTrue`: **the uncut cap of `V Vᵛ` commutes with the passages through the mirror strings**.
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

variable {A₁ B₁ K₁ C₂ B₂ K₂ D₂ Tt : Type} [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
  [Fintype K₁] [DecidableEq K₁] [Fintype C₂] [DecidableEq C₂] [Fintype B₂] [DecidableEq B₂] [Fintype K₂]
  [DecidableEq K₂] [Fintype D₂] [DecidableEq D₂] [Fintype Tt] [DecidableEq Tt]

/-- **Matrices agreeing on the tensor vectors through two coisometries agree.** -/
theorem eq_of_capTests (e₁ : Matrix B₁ K₁ ℂ) (he₁ : e₁ * e₁ᴴ = 1) (e₂ : Matrix B₂ K₂ ℂ) (he₂ : e₂ * e₂ᴴ = 1)
    {A B : Matrix Tt ((A₁ × B₁) × ((C₂ × B₂) × D₂)) ℂ}
    (h : ∀ (a₁ : A₁) (κ₁ : K₁) (c₂ : C₂) (κ₂ : K₂) (d₂ : D₂),
      A *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Pi.single a₁ 1) (e₁ *ᵥ Pi.single κ₁ 1))
          (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Pi.single c₂ 1) (e₂ *ᵥ Pi.single κ₂ 1))
            (Pi.single d₂ 1)) =
        B *ᵥ Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Pi.single a₁ 1) (e₁ *ᵥ Pi.single κ₁ 1))
          (Evaluation.Frames.tensorVec (Evaluation.Frames.tensorVec (Pi.single c₂ 1) (e₂ *ᵥ Pi.single κ₂ 1))
            (Pi.single d₂ 1))) :
    A = B := by
  set Sp : Matrix ((A₁ × B₁) × ((C₂ × B₂) × D₂)) ((A₁ × K₁) × ((C₂ × K₂) × D₂)) ℂ :=
    ((1 : Matrix A₁ A₁ ℂ) ⊗ₖ e₁) ⊗ₖ (((1 : Matrix C₂ C₂ ℂ) ⊗ₖ e₂) ⊗ₖ (1 : Matrix D₂ D₂ ℂ)) with hSp
  have hco : Sp * Spᴴ = 1 := by
    simp only [hSp, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, he₁, he₂,
      Matrix.one_kronecker_one]
  refine eq_of_mul_coiso hco (Matrix.ext_of_mulVec_single fun i => ?_)
  obtain ⟨⟨a₁, κ₁⟩, ⟨⟨c₂, κ₂⟩, d₂⟩⟩ := i
  simp only [single_pair_tensorVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSp]
  simp only [kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  exact h a₁ κ₁ c₂ κ₂ d₂

end Tests

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (a a' : Bool) (S₃ : List Bool)

local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k
local notation "JJ" => ListTupC M k × (Fin q × Fin q)
local notation "SA" => ListTupC M k × strType q (S₀ ++ [a])
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "tv" => Evaluation.Frames.tensorVec

/-- The uncut cap of `V Vᵛ` beside the lists, from the coordinates of `S V Vᵛ S'`. -/
def capTrueMat : Matrix (NN × strType q ((S₀ ++ [a]) ++ (a' :: S₃)))
    (NN × strType q ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃))) ℂ :=
  (1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) (S₀ ++ [a]) (a' :: S₃) true

/-- **The uncut cap after the gluing** (15.uncutcap): `c (1 ⊗ cap) G = Θ_{S,S'} (1 ⊗ Ψ ⊗ 1)`. -/
theorem uncutCapTrue_glued :
    kappaConst pair • (capTrueMat M k S₀ a a' S₃ *
        gluedTrue M k r S₀ a a' S₃) =
      gluingC M k r S₀ a a' S₃ * midTrue M k r S₀ a a' S₃ := by
  refine eq_of_capTests εA (concatGen_coisometry (listL k) M.AR) εA (concatGen_coisometry (listL k) M.AR)
    fun a₁ κ₁ c₂ κ₂ d₂ => ?_
  obtain ⟨κ, κ'⟩ := κ₁
  obtain ⟨μ, μ'⟩ := κ₂
  rw [single_pair_tensorVec κ κ', single_pair_tensorVec μ μ', Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  exact uncutCapTrue_glued_tv M k r S₀ a a' S₃ _ _ _ _ _ _ _

variable (hfin : FinitePowerRays (transportedProjection (transferAmbPassC M k) (transferRangeProjC M k r)))

include hfin in
/-- **The gluing `G` commutes with the passages.** -/
theorem gluedTrue_commutes (hk : 0 < k) :
    CommutesPass (successiveCarrierPassage
        (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [a])) (transferPassC M k r))
        (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r [true, false]) (transferPassC M k r))
          (stringPassColumn M k r (a' :: S₃))))
      (stringPassColumn M k r ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃))) (gluedTrue M k r S₀ a a' S₃) := by
  have h1 : CommutesPass (successiveCarrierPassage
        (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [a])) (transferPassC M k r))
        (stringPassColumn M k r (true :: false :: a' :: S₃)))
      (stringPassColumn M k r ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃)))
      (gluingC M k r S₀ a true (false :: a' :: S₃)) :=
    stringPass_gluingColumn M k r hfin hk S₀ a true (false :: a' :: S₃)
  have h2 : CommutesPass (successiveCarrierPassage
        (successiveCarrierPassage (stringPassColumn M k r [true, false]) (transferPassC M k r))
        (stringPassColumn M k r (a' :: S₃)))
      (stringPassColumn M k r (true :: false :: a' :: S₃)) (gluingC M k r [true] false a' S₃) :=
    stringPass_gluingColumn M k r hfin hk [true] false a' S₃
  exact ((CommutesPass.passOne (cX := successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [a]))
    (transferPassC M k r))).passKron h2).passComp h1

include hfin in
/-- **`1 ⊗ Ψ ⊗ 1`, regrouped, commutes with the passages.** -/
theorem midTrue_commutes (hk : 0 < k) :
    CommutesPass (successiveCarrierPassage
        (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [a])) (transferPassC M k r))
        (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r [true, false]) (transferPassC M k r))
          (stringPassColumn M k r (a' :: S₃))))
      (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [a])) (transferPassC M k r))
        (stringPassColumn M k r (a' :: S₃))) (midTrue M k r S₀ a a' S₃) := by
  have hA := commutesPass_assoc (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [a])) (transferPassC M k r))
    (successiveCarrierPassage (stringPassColumn M k r [true, false]) (transferPassC M k r))
    (stringPassColumn M k r (a' :: S₃))
  have hB := ((commutesPass_assoc (stringPassColumn M k r (S₀ ++ [a])) (transferPassC M k r)
    (successiveCarrierPassage (stringPassColumn M k r [true, false]) (transferPassC M k r))).adjoint_of_unitary
      assocMat_unitary.1 assocMat_unitary.2).passKron (CommutesPass.passOne (cX := stringPassColumn M k r (a' :: S₃)))
  have hM := ((CommutesPass.passOne (cX := stringPassColumn M k r (S₀ ++ [a]))).passKron
    (hostMid_commutes M k r hfin hk)).passKron (CommutesPass.passOne (cX := stringPassColumn M k r (a' :: S₃)))
  have h := (hA.passComp hB).passComp hM
  unfold midTrue
  simpa only [Matrix.mul_assoc] using h

/-- The gluing map absorbs the return to the place on its last source factor. -/
theorem gluingC_mul_returning (S₀' : List Bool) (b b' : Bool) (S₁ : List Bool) :
    gluingC M k r S₀' b b' S₁ * ((1 : Matrix ((ListTupC M k × strType q (S₀' ++ [b])) × JJ)
        ((ListTupC M k × strType q (S₀' ++ [b])) × JJ) ℂ) ⊗ₖ
        returning (KK) (listL k) (placeC M k r) (b' :: S₁)) = gluingC M k r S₀' b b' S₁ := by
  rw [gluing_eq_piecesColumn]
  simp only [Matrix.mul_assoc]
  rw [glueSourceCutColumn, ← mul_kronecker_mul, Matrix.mul_one, returning_idem _ _ _ _ (pR_idemColumn M k r)]

/-- The return to the place absorbs the gluing map. -/
theorem returning_mul_gluingC (S₀' : List Bool) (b b' : Bool) (S₁ : List Bool) :
    returning (KK) (listL k) (placeC M k r) ((S₀' ++ [b]) ++ (b' :: S₁)) * gluingC M k r S₀' b b' S₁ =
      gluingC M k r S₀' b b' S₁ := by
  rw [gluing_eq_piecesColumn]
  simp only [← Matrix.mul_assoc]
  rw [returning_idem _ _ _ _ (pR_idemColumn M k r)]

/-- **`G G^* = λ⁴ R`.** -/
theorem gluedTrue_coGram :
    gluedTrue M k r S₀ a a' S₃ * (gluedTrue M k r S₀ a a' S₃)ᴴ =
      (lamRColumn pair ^ 2 * lamRColumn pair ^ 2) •
        returning (KK) (listL k) (placeC M k r) ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃)) := by
  have c2 : gluingC M k r [true] false a' S₃ * (gluingC M k r [true] false a' S₃)ᴴ =
      lamRColumn pair ^ 2 • returning (KK) (listL k) (placeC M k r) (true :: false :: a' :: S₃) :=
    gluing_coGramColumn M k r [true] false a' S₃
  have c1 := gluing_coGramColumn M k r S₀ a true (false :: a' :: S₃)
  have hB := gluingC_mul_returning M k r S₀ a true (false :: a' :: S₃)
  unfold gluedTrue
  rw [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ ⊗ₖ _), ← mul_kronecker_mul, Matrix.one_mul, c2, kronecker_smul,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hB, c1, smul_smul]

include hfin in
/-- **The uncut cap of `V Vᵛ` commutes with the passages through the mirror strings** (10h at one number), for
`S = S₀ a` and `S' = a' S₃`. -/
theorem stringPass_uncutCapTrue (hk : 0 < k) :
    CommutesPass (stringPassColumn M k r ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃)))
      (stringPassColumn M k r ((S₀ ++ [a]) ++ (a' :: S₃)))
      (capTrueMat M k S₀ a a' S₃ *
        returning (KK) (listL k) (placeC M k r) ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃))) := by
  set R₁ := returning (KK) (listL k) (placeC M k r) ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃)) with hR₁
  have hκ := kappaConst_ne_zero M
  have hRG : R₁ * gluedTrue M k r S₀ a a' S₃ = gluedTrue M k r S₀ a a' S₃ := by
    unfold gluedTrue
    rw [← Matrix.mul_assoc, hR₁, returning_mul_gluingC M k r S₀ a true (false :: a' :: S₃)]
  have hfT : CommutesPass (successiveCarrierPassage
        (successiveCarrierPassage (stringPassColumn M k r (S₀ ++ [a])) (transferPassC M k r))
        (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M k r [true, false]) (transferPassC M k r))
          (stringPassColumn M k r (a' :: S₃))))
      (stringPassColumn M k r ((S₀ ++ [a]) ++ (a' :: S₃)))
      ((capTrueMat M k S₀ a a' S₃ * R₁) * gluedTrue M k r S₀ a a' S₃) := by
    have e : (capTrueMat M k S₀ a a' S₃ * R₁) *
        gluedTrue M k r S₀ a a' S₃ =
        (kappaConst pair)⁻¹ • (gluingC M k r S₀ a a' S₃ * midTrue M k r S₀ a a' S₃) := by
      rw [← uncutCapTrue_glued, smul_smul, inv_mul_cancel₀ hκ, one_smul, Matrix.mul_assoc, hRG]
    rw [e]
    exact ((midTrue_commutes M k r S₀ a a' S₃ hfin hk).passComp
      (stringPass_gluingColumn M k r hfin hk S₀ a a' S₃)).passSmul _
  have hκ' : lamRColumn pair ^ 2 * lamRColumn pair ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (lamR_ne_zeroColumn (pair := pair))) (pow_ne_zero 2 (lamR_ne_zeroColumn (pair := pair)))
  have hf : (capTrueMat M k S₀ a a' S₃ * R₁) * R₁ =
      capTrueMat M k S₀ a a' S₃ * R₁ := by
    rw [Matrix.mul_assoc, hR₁, returning_idem _ _ _ _ (pR_idemColumn M k r)]
  have hc : stringPassColumn M k r ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃)) *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R₁) =
      stringPassColumn M k r ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃)) :=
    mul_oneKron_of_blocks fun x e =>
      ((stringPass_onRangeColumn M k r hfin hk ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃))).2.2.1 x e).1
  exact commutesPass_of_mul_onto hκ' (gluedTrue_commutes M k r S₀ a a' S₃ hfin hk) hfT
    (gluedTrue_coGram M k r S₀ a a' S₃) hf hc

end SymPlGH.Paper.Section15Steps.Corner
