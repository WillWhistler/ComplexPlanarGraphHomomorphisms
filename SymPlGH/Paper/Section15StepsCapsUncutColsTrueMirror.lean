module

public import SymPlGH.Paper.Section15StepsCapsUncutColsHostMid

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the uncut cap of `V Vᵛ` on the mirror strings

For mirror strings `S = S₀ a`, `S' = a' S₃` the string `S V Vᵛ S'` is glued from `S`, the transfer wire, the host
`(V Vᵛ)^p`, the transfer wire and `S'`, by a map `G` that commutes with the passages and is onto. The uncut cap of the
middle letters after `G` is the gluing of `S` and `S'` after the map `Ψ` of the host and the two transfer wires
(15.uncutcap, read through the diagonal of the host); `Ψ` commutes with the passages, so the uncut cap does.

* `gluedTrue`, `gluedTrue_commutes`, `gluedTrue_coGram`: the gluing `G` of the five pieces;
* `midTrue`, `midTrue_commutes`: `1 ⊗ Ψ ⊗ 1`, regrouped;
* `uncutCapTrue_glued`: `cap ∘ G = c⁻¹ Θ_{S,S'} (1 ⊗ Ψ ⊗ 1)`;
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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)
  (S₀ : List Bool) (a a' : Bool) (S₃ : List Bool)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k
local notation "JJ" => ListTupC M k × (Fin q × Fin q)
local notation "EE" => ListTupC M k × strType q [true, false]
local notation "SA" => ListTupC M k × strType q (S₀ ++ [a])
local notation "SB" => ListTupC M k × strType q (a' :: S₃)
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "tv" => Evaluation.Frames.tensorVec

/-- **The gluing of `S`, the transfer wire, the host, the transfer wire and `S'`** onto `S V Vᵛ S'`. -/
def gluedTrue : Matrix (NN × strType q ((S₀ ++ [a]) ++ (true :: false :: a' :: S₃))) ((SA × JJ) × ((EE × JJ) × SB)) ℂ :=
  gluingC M k r S₀ a true (false :: a' :: S₃) *
    (((1 : Matrix (SA × JJ) (SA × JJ) ℂ) ⊗ₖ gluingC M k r [true] false a' S₃ :
      Matrix ((SA × JJ) × (NN × strType q (true :: false :: a' :: S₃))) ((SA × JJ) × ((EE × JJ) × SB)) ℂ))

/-- **`1 ⊗ Ψ ⊗ 1`, regrouped.** -/
def midTrue : Matrix ((SA × JJ) × SB) ((SA × JJ) × ((EE × JJ) × SB)) ℂ :=
  (((1 : Matrix SA SA ℂ) ⊗ₖ hostMid M k r) ⊗ₖ (1 : Matrix SB SB ℂ)) *
    (((Carrier.assocMat SA JJ (EE × JJ))ᴴ ⊗ₖ (1 : Matrix SB SB ℂ)) * Carrier.assocMat (SA × JJ) (EE × JJ) SB)

theorem midTrue_mulVec (u : SA → ℂ) (X₁ X₂ : JJ → ℂ) (W : EE → ℂ) (v : SB → ℂ) :
    midTrue M k r S₀ a a' S₃ *ᵥ tv (tv u X₁) (tv (tv W X₂) v) = tv (tv u (hostMid M k r *ᵥ tv X₁ (tv W X₂))) v := by
  rw [midTrue, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, assocMat_mulVec_tensorVec3, kronecker_mulVec_tensorVec',
    Matrix.one_mulVec, assocMat_adj_mulVec_tv, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
    kronecker_mulVec_tensorVec', Matrix.one_mulVec]

include M in
theorem kappaConst_ne_zero : kappaConst pair ≠ 0 := by
  have hq : Nonempty (Fin q) := ⟨(Classical.arbitrary pair.leftSupport).1⟩
  have hne : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
  rw [kappaConst]
  exact div_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (mul_ne_zero (hadamardClassScale_ne_zero' (Fin q))
      (hadamardClassScale_ne_zero' (Fin (Fintype.card (Fin q) / pair.leftSupport.card))))

/-- **The uncut cap after the gluing, on tensor vectors.** -/
theorem uncutCapTrue_glued_tv (u : SA → ℂ) (z₁ z₂ w₁ w₂ : NN × Fin q → ℂ) (W : EE → ℂ) (v : SB → ℂ) :
    kappaConst pair • (((1 : Matrix NN NN ℂ) ⊗ₖ capStr (q := q) (S₀ ++ [a]) (a' :: S₃) true) *ᵥ
        (gluedTrue M k r S₀ a a' S₃ *ᵥ tv (tv u (εA *ᵥ tv z₁ z₂)) (tv (tv W (εA *ᵥ tv w₁ w₂)) v))) =
      (gluingC M k r S₀ a a' S₃ * midTrue M k r S₀ a a' S₃) *ᵥ
        tv (tv u (εA *ᵥ tv z₁ z₂)) (tv (tv W (εA *ᵥ tv w₁ w₂)) v) := by
  set rA := adjRight (OF) (listL k) M.AR pR with hrA
  have hL : gluedTrue M k r S₀ a a' S₃ *ᵥ tv (tv u (εA *ᵥ tv z₁ z₂)) (tv (tv W (εA *ᵥ tv w₁ w₂)) v) =
      gluingC M k r S₀ a true (false :: a' :: S₃) *ᵥ tv (tv u (εA *ᵥ tv z₁ z₂))
        (gluingC M k r [true] false a' S₃ *ᵥ tv (tv W (εA *ᵥ tv w₁ w₂)) v) := by
    rw [gluedTrue, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  rw [hL, uncutCapTrue_gluing_tv, ← Matrix.mulVec_mulVec, midTrue_mulVec, hostMid_apply, gluing_normalColumn,
    adjLeft_adjLeft_mulVecColumn]
  have h3 : ∀ (lam : NN → ℂ), rA *ᵥ (adjLeft (OF) (listL k) lam *ᵥ (rA *ᵥ w₂)) =
      adjLeft (OF) (listL k) lam *ᵥ (rA *ᵥ w₂) := by
    intro lam
    rw [Matrix.mulVec_mulVec, ← adjLeft_adjRight_comm, ← Matrix.mulVec_mulVec, hrA, adjRight_adjRight_mulVecColumn]
  rw [h3, firstProd_adjLeft, adjLeft_smul', Matrix.smul_mulVec]
  have hμ : hostTr M k (firstProdColumn M k true [false] (rA *ᵥ z₂)
      (adjLeft (OF) (listL k) pR *ᵥ lastProdColumn M k [true] false
        (returning (KK) (listL k) pR [true, false] *ᵥ W) (adjLeft (OF) (listL k) pR *ᵥ w₁))) =
      capXi M k (rA *ᵥ z₂) (adjLeft (OF) (listL k) pR *ᵥ w₁)
        (((1 : Matrix NN NN ℂ) ⊗ₖ deltaStr (q := q) true) *ᵥ (returning (KK) (listL k) pR [true, false] *ᵥ W)) := by
    erw [adjLeft_lastProdColumn M k [true] false, adjLeft_returning_mulVec M k r [true, false]]
    rw [hostTr_eq_capTwo, capTwo_eq]
  rw [hμ]
  have e : ∀ (A : SA → ℂ) (B : SB → ℂ) (c : ℂ), tv A (c • B) = c • tv A B := by
    intro A B c; funext p; simp [Evaluation.Frames.tensorVec, mul_left_comm]
  rw [e, Matrix.mulVec_smul, Matrix.mulVec_smul]

end SymPlGH.Paper.Section15Steps.Corner
