module

public import SymPlGH.Evaluation.Odd.Fine.CornerRightSquare
public import SymPlGH.Evaluation.Odd.Structure.FineLeftAct
public import SymPlGH.Core.Native.NativeSameClassProduct

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right action of the fine algebra on the corner is natural for the codes (Lemma 15.16)

The proof of Lemma 15.16: `act'(y ⊗ d) := j_L(d) y` is actual, since `j_L(d)` is the composite of the mask,
the source, the left neutral action of `h_R^(1/2) J_L d` on the left carrier, the conjugate source and the mask
(Lemma 15.16).

* `familyAct_eq_copy`: in the coordinates of the masked source `U`, the right action `act'` is the
  compression `U^* copy^* (U ⊗ J)` of the pointwise product of the left carrier with the neutral algebra,
  through the fine incidence `J`, up to the class scale;
* `familyAct_hom`: hence `act'` is natural for every code family in which `U`, `J` and the pointwise
  product are natural;
* `seedColumns_through`: the curries `|e_y⟩⟨w̄|` read through `U ⊗ conj U` are `(U ⊗ conj U w) r⁻¹`;
* `hostCurry_hom`, `sHostMatrix_hom`, `cornerPassage_hom`: the curries `t₀ = G_L^* (U ⊗ conj U w) r⁻¹`,
  the S-host and the corner passage `c~ = |S|⁻¹ (t₀^* ⊗ 1) c^S (1 ⊗ t₀)` are natural for every code family
  in which `G_L`, `U`, the vector `conj U w`, `R_L` and `S` are natural.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
open scoped Classical Matrix Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S : Finset (Fin q)}

/-- **The corner action is a compression of the pointwise product** (Lemma 15.16):
`act' = s⁻¹ U^* copy^* (U ⊗ J)`, `s` the class scale and `J` the fine incidence. -/
theorem familyAct_eq_copy {C : MaskedHadamardClassNumbering H S} (F : MaskedDoubleHadamardForm C)
    (hadamard : H.IsHadamard) :
    familyAct F.referenceSourceEndInclusion =
      (hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)))⁻¹ •
        (C.maskedSourceᴴ * (coordinateCopy (C := Fin q))ᴴ * (C.maskedSource ⊗ₖ fineIncidence C)) := by
  have : Nonempty (Fin (Fintype.card (Fin q) / S.card)) := ⟨C.referenceClass⟩
  have hs : hadamardClassScale (Fin (Fintype.card (Fin q) / S.card)) ≠ 0 := by
    intro h0
    have e := hadamardClassScale_mul_self (D := Fin (Fintype.card (Fin q) / S.card))
    rw [h0, mul_zero] at e
    exact (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) e.symm
  ext x ⟨s, l⟩
  have hc := congrFun (congrFun (F.fineSourceCorner_eq_transpose hadamard l) x) s
  simp only [Matrix.of_apply] at hc
  rw [Matrix.smul_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [familyAct, Matrix.of_apply, ← hc, MaskedHadamardClassNumbering.fineSourceCorner,
    coordinateCopy_adjoint_mul_apply, kroneckerMap_apply, fineIncidence_eq_smul,
    Matrix.smul_apply, classIndicatorOne, smul_eq_mul]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  field_simp

/-- The column of a state. -/
def seedStateCol {Y : Type} (w : Y → ℂ) : Matrix Y Unit ℂ := Matrix.of fun y _ => w y

/-- **The curries read through `U ⊗ conj U`**: `(U ⊗ conj U) T_w = (U ⊗ conj U w) r⁻¹`. -/
theorem seedColumns_through {Y I : Type} [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    (U : Matrix I Y ℂ) (w : Y → ℂ) :
    (U ⊗ₖ U.map star) * seedColumns w =
      (U ⊗ₖ (U.map star * seedStateCol w)) * (CodeFamily.Carrier.rightUnitorMat Y)ᴴ := by
  ext ⟨i, j⟩ y
  have lhs : ((U ⊗ₖ U.map star) * seedColumns w) (i, j) y = ∑ b, U i y * (U.map star j b * w b) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, seedColumns, Matrix.of_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    exact Finset.sum_congr rfl fun b _ => by simp only [ite_true]; ring
  have rhs : ((U ⊗ₖ (U.map star * seedStateCol w)) * (CodeFamily.Carrier.rightUnitorMat Y)ᴴ) (i, j) y =
      U i y * ∑ b, U.map star j b * w b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply,
      apply_ite (star : ℂ → ℂ), star_one, star_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb]) (by simp)]
    simp only [ite_true, Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply, seedStateCol, Matrix.of_apply]
  rw [lhs, rhs, Finset.mul_sum]

/-- **The curries of the corner in the host are natural.** -/
theorem hostCurry_hom {Y I Z : Type} [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I] [Fintype Z]
    [DecidableEq Z] {σ : Type} [Fintype σ] [DecidableEq σ] {Fc : CodeFamily σ} {Yc : Fc.Carrier Y}
    {L1 Lv : Fc.Carrier I} {Zc : Fc.Carrier Z} {U : Matrix I Y ℂ} {v : Matrix I Unit ℂ}
    {G : Matrix (I × I) Z ℂ} (hU : CodeFamily.Carrier.Hom Yc L1 U)
    (hv : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC Fc) Lv v)
    (hG : CodeFamily.Carrier.Hom Zc (L1.tensor Lv) G) :
    CodeFamily.Carrier.Hom Yc Zc (Gᴴ * ((U ⊗ₖ v) * (CodeFamily.Carrier.rightUnitorMat Y)ᴴ)) :=
  ((CodeFamily.Carrier.hom_rightUnitor Yc).adjoint.comp (hU.kron hv)).comp hG.adjoint

/-- **The S-host matrix is natural** when `R_L` and `S` are. -/
theorem sHostMatrix_hom {σ : Type} [Fintype σ] [DecidableEq σ] {Fc : CodeFamily σ}
    {DL : Fc.Carrier S} {AR : Fc.Carrier (Fin q)} {r : Matrix (S × S) (S × S) ℂ}
    {s4 : Matrix (Fin q × S) (S × Fin q) ℂ} (hr : CodeFamily.Carrier.Hom (DL.tensor DL) (DL.tensor DL) r)
    (hs : CodeFamily.Carrier.Hom (DL.tensor AR) (AR.tensor DL) s4) :
    CodeFamily.Carrier.Hom (DL.tensor (DL.tensor AR)) ((DL.tensor AR).tensor DL) (sHostMatrix r s4) := by
  rw [sHostMatrix_eq_assoc]
  simp only [Matrix.mul_assoc]
  exact ((((CodeFamily.Carrier.Hom.assoc DL DL AR).comp (hr.kron (CodeFamily.Carrier.Hom.id AR))).comp
    (CodeFamily.Carrier.Hom.assoc DL DL AR).adjoint).comp
    ((CodeFamily.Carrier.Hom.id DL).kron hs)).comp (CodeFamily.Carrier.Hom.assoc DL AR DL)

/-- **The corner passage is natural** (the proof of Lemma 15.16): a compression `c (t^* ⊗ 1) c^S (1 ⊗ t)` of a
natural S-host by a natural `t` is natural. -/
theorem cornerPassage_hom {Y : Type} [Fintype Y] [DecidableEq Y] {σ : Type} [Fintype σ] [DecidableEq σ]
    {Fc : CodeFamily σ} {DL : Fc.Carrier S} {AR : Fc.Carrier (Fin q)} {Yc : Fc.Carrier Y}
    {sH : Matrix ((S × Fin q) × S) (S × (S × Fin q)) ℂ} {t : Matrix (S × Fin q) Y ℂ}
    (hsH : CodeFamily.Carrier.Hom (DL.tensor (DL.tensor AR)) ((DL.tensor AR).tensor DL) sH)
    (ht : CodeFamily.Carrier.Hom Yc (DL.tensor AR) t) (c : ℂ) :
    CodeFamily.Carrier.Hom (DL.tensor Yc) (Yc.tensor DL)
      (c • (((tᴴ ⊗ₖ (1 : Matrix S S ℂ)) * sH) * ((1 : Matrix S S ℂ) ⊗ₖ t))) := by
  rw [Matrix.mul_assoc]
  exact CodeFamily.Carrier.Hom.smul _
    ((((CodeFamily.Carrier.Hom.id DL).kron ht).comp hsH).comp (ht.adjoint.kron (CodeFamily.Carrier.Hom.id DL)))

end SymPlGH.TwoSorted
