module

public import SymPlGH.Paper.Section15StepsCapsUncutColsCore

/-!
# Section 15.11, Lemma 15.52 ((10h)) on the other side: the map `Ψ` on concatenated pieces

On `ε(z₁ ⊗ z₂) ⊗ W ⊗ ε(w₁ ⊗ w₂)` the map `Ψ = Φ (1 ⊗ κ ⊗ 1)` is `ε(l(p) z₁ ⊗ c tr(r(p) z₂ · R W · l(p) w₁) r(p) w₂)`,
the constant `c` being that of the diagonal of `κ`: the middle map `Φ` contracts the two corner letters of each term
of `κ W` with the neighbouring letters, and the sum of these contractions is the contraction of the diagonal of
`κ W`, a multiple of the diagonal of `W`.

* `cornerCupVec_eq`, `hostKappa_mulVec`: `κ W = ∑_s (diag W) · v_s ⊗ u_s`;
* `capXi_sum`, `capXi_smul`: the contraction of a diagonal is linear;
* `hostMid_apply`.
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

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "NN" => ListTupC M k
local notation "T'" => pair.leftSupport
local notation "FF" => ListTupC M k × strType q [false]
local notation "TT" => ListTupC M k × strType q [true]
local notation "JJ" => ListTupC M k × (Fin q × Fin q)
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "tv" => Evaluation.Frames.tensorVec

theorem tensorVec_finsum_right {X Y : Type} (a : X → ℂ) (b : T' → Y → ℂ) : tv a (∑ s, b s) = ∑ s, tv a (b s) := by
  funext p
  simp [Evaluation.Frames.tensorVec, Finset.mul_sum, Finset.sum_apply]

theorem tensorVec_finsum_left {X Y : Type} (a : T' → X → ℂ) (b : Y → ℂ) : tv (∑ s, a s) b = ∑ s, tv (a s) b := by
  funext p
  simp [Evaluation.Frames.tensorVec, Finset.sum_mul, Finset.sum_apply]

theorem cornerCupVec_eq : cornerCupVec M k r = ∑ s : T', tv (cornerV M k r s) (cornerU M k r s) := by
  funext ⟨a, b⟩
  rw [cornerCupVec, Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · simp only [Matrix.kroneckerMap_apply, SymPlGH.Paper.StepsDualYB.mateCup, Matrix.of_apply, if_true, mul_one,
      Evaluation.Frames.tensorVec]
    rw [← cornerInsF_single M k r s, ← cornerInsT_single M k r s]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  · intro s' _ hs
    simp [SymPlGH.Paper.StepsDualYB.mateCup, Ne.symm hs]
  · simp

theorem assocMat_mulVec_tensorVec3 {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (a : X → ℂ) (b : Y → ℂ) (c : Z → ℂ) :
    Carrier.assocMat X Y Z *ᵥ tv a (tv b c) = tv (tv a b) c := by
  funext ⟨⟨x, y⟩, z⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x, (y, z))]
  · simp [Carrier.assocMat, Evaluation.Frames.tensorVec, mul_assoc]
  · rintro ⟨x', y', z'⟩ _ hne
    have : ¬ (x = x' ∧ y = y' ∧ z = z') := by rintro ⟨rfl, rfl, rfl⟩; exact hne rfl
    simp only [Carrier.assocMat, Matrix.of_apply]
    rw [if_neg this, zero_mul]
  · simp

theorem assocMat_adj_mulVec_tv {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
    [DecidableEq Z] (a : X → ℂ) (b : Y → ℂ) (c : Z → ℂ) :
    (Carrier.assocMat X Y Z)ᴴ *ᵥ tv (tv a b) c = tv a (tv b c) := by
  rw [← assocMat_mulVec_tensorVec3 a b c, Matrix.mulVec_mulVec, assocMat_unitary.1, Matrix.one_mulVec]

/-- **`κ W` as a sum over the corner basis.** -/
theorem hostKappa_mulVec (W : NN × strType q [true, false] → ℂ) :
    hostKappa M k r *ᵥ W =
      ∑ s : T', tv (cornerActF M k *ᵥ tv ((diagIns M k r)ᴴ *ᵥ W) (cornerV M k r s)) (cornerU M k r s) := by
  rw [hostKappa, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecInsR_mulVec,
    cornerCupVec_eq, tensorVec_finsum_right, Matrix.mulVec_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [assocMat_mulVec_tensorVec3, kronecker_mulVec_tensorVec', Matrix.one_mulVec]

theorem capXi_sum (b e : NN × Fin q → ℂ) (f : T' → NN × Fin q → ℂ) :
    capXi M k b e (∑ s, f s) = ∑ s, capXi M k b e (f s) := by
  funext g
  simp only [capXi, Finset.sum_apply, Matrix.mulVec_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : (fun h => ∑ c, (adjRight (OF) (listL k) M.AR (fun h' => e (h', x)) *ᵥ f c) (h, x)) =
      ∑ c, fun h => (adjRight (OF) (listL k) M.AR (fun h' => e (h', x)) *ᵥ f c) (h, x) := by
    funext h; rw [Finset.sum_apply]
  rw [e1, adjRight_finsum, Matrix.sum_mulVec, Finset.sum_apply]

theorem capXi_smul (b e f : NN × Fin q → ℂ) (c : ℂ) : capXi M k b e (c • f) = c • capXi M k b e f := by
  funext g
  simp only [capXi, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : (fun h => c * (adjRight (OF) (listL k) M.AR (fun h' => e (h', x)) *ᵥ f) (h, x)) =
      c • fun h => (adjRight (OF) (listL k) M.AR (fun h' => e (h', x)) *ᵥ f) (h, x) := rfl
  rw [e1, adjRight_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

theorem adjLeft_sum' {Y : Type} [Fintype Y] [DecidableEq Y] (η : T' → NN → ℂ) :
    adjLeft (Y := Y) (OF) (listL k) (∑ s, η s) = ∑ s, adjLeft (Y := Y) (OF) (listL k) (η s) := by
  ext ⟨g, y⟩ ⟨g', y'⟩
  simp only [adjLeft, listLeft, leftMulM, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.sum_apply,
    Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem adjLeft_smul' {Y : Type} [Fintype Y] [DecidableEq Y] (η : NN → ℂ) (c : ℂ) :
    adjLeft (Y := Y) (OF) (listL k) (c • η) = c • adjLeft (Y := Y) (OF) (listL k) η := by
  have hl : listLeft (OF) (listL k) (c • η) = c • listLeft (OF) (listL k) η := by
    ext a b
    simp only [listLeft, leftMulM, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [adjLeft, adjLeft, hl, Matrix.smul_kronecker]

/-- **The map `Ψ` on concatenated pieces.** -/
theorem hostMid_apply (z₁ z₂ w₁ w₂ : NN × Fin q → ℂ) (W : NN × strType q [true, false] → ℂ) :
    hostMid M k r *ᵥ tv (εA *ᵥ tv z₁ z₂) (tv W (εA *ᵥ tv w₁ w₂)) =
      εA *ᵥ tv (adjLeft (OF) (listL k) pR *ᵥ z₁)
        (adjLeft (OF) (listL k) (kappaConst pair • capXi M k (adjRight (OF) (listL k) M.AR pR *ᵥ z₂)
            (adjLeft (OF) (listL k) pR *ᵥ w₁)
            (((1 : Matrix NN NN ℂ) ⊗ₖ deltaStr (q := q) true) *ᵥ (returning (KK) (listL k) pR [true, false] *ᵥ W))) *ᵥ
          (adjRight (OF) (listL k) M.AR pR *ᵥ w₂)) := by
  set b := adjRight (OF) (listL k) M.AR pR *ᵥ z₂ with hb
  set e := adjLeft (OF) (listL k) pR *ᵥ w₁ with he
  set Y : T' → FF → ℂ := fun s => cornerActF M k *ᵥ tv ((diagIns M k r)ᴴ *ᵥ W) (cornerV M k r s) with hY
  have h1 : hostMid M k r *ᵥ tv (εA *ᵥ tv z₁ z₂) (tv W (εA *ᵥ tv w₁ w₂)) =
      ∑ s : T', middleMap M k r *ᵥ tv (εA *ᵥ tv z₁ z₂) (tv (Y s) (tv (cornerU M k r s) (εA *ᵥ tv w₁ w₂))) := by
    rw [hostMid, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      kronecker_mulVec_tensorVec', Matrix.one_mulVec, hostKappa_mulVec, tensorVec_finsum_left, Matrix.mulVec_sum, tensorVec_finsum_right,
      Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [assocMat_adj_mulVec_tv]
  rw [h1]
  simp only [middleMap_apply]
  rw [← Matrix.mulVec_sum, ← tensorVec_finsum_right, ← Matrix.sum_mulVec, ← adjLeft_sum']
  congr 3
  simp only [junctionCap_eq_capTwo, capTwo_eq]
  rw [← capXi_sum, kappaDiag M k r W, capXi_smul]

end SymPlGH.Paper.Section15Steps.Corner
