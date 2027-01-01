module

public import SymPlGH.Evaluation.Odd.Fine.TwistHost
public import SymPlGH.Evaluation.Odd.Fine.PaddedPresentation

/-!
# The free presentations of the cuts under the slot action (Lemmas 13.27 and 15.16)

Lemmas 13.27 and 15.16 (under the seed
identification `pP = p calA` the two free presentations are `pK ⊗ D_L` and `D_L ⊗ pK`, the `p` cut passing `D_L`).

The slot action fixes the vectors `1 ⊗ y` of an opening (`α_g η = η`), so the free presentations of the openings and
of their cuts are natural for twisted unitaries, with the identity on the coordinates `Y` of the carrier:

* `carrierTwist_unitTensor`: `(Vᴴ α_g V ⊗ 1) û = û`;
* `presentMap_twist`, `presentLeft_twist`, `presentMapR_twist`, `presentRight_twist`: the free presentations of
  `F(P) ⊗_K Z` and `Z ⊗_K F(P)` carry `(Vᴴ α_g V ⊗ 1) ⊗ u` to `1 ⊗ u` for a twisted unitary `u` of `Z`;
* `presentCut_twist`, `presentCutRight_twist`: the same for a cut `ι : D → F(P)` of twisted correspondences;
* `padPresentL_twist`, `padPresentR_twist`: **the padded presentations of a descended probe carry the twisted
  unitary of `(M ⊗ (X ⊗ A)) ⊗ H` to the identity of `Y` tensored with the twisted unitary of `(M ⊗ A) ⊗ H`**, for a
  Morita factor (resp. its mate) of twisted correspondences.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (h_vv : V * Vᴴ = 1)
  (g : SlotPerm (F.slotCount sort))
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)

/-- **The slot action fixes the vectors `1 ⊗ y` of the opening.** -/
theorem carrierTwist_unitTensor :
    (carrierTwist R hV hp h_vv g P pP).U * unitTensor R hV hp P pP = unitTensor R hV hp P pP := by
  have e : cornerSlotMat R V g * (Vᴴ * R.unitCol) = Vᴴ * R.unitCol := by
    unfold cornerSlotMat
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h_vv, Matrix.one_mul, Matrix.mul_assoc, slotAct_unit R g]
  have key : ∀ a, ∑ b, cornerSlotMat R V g a b * (Vᴴ * R.unitCol) b () = (Vᴴ * R.unitCol) a () := fun a => by
    have h := congrFun (congrFun e a) ()
    rwa [Matrix.mul_apply] at h
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin r × Y) Y ℂ, T = unitTensor R hV hp P pP := ⟨_, rfl⟩
  have hT' : T = Matrix.of fun (q : Fin r × Y) (y : Y) => (Vᴴ * R.unitCol) q.1 () * if q.2 = y then 1 else 0 := hT
  have plain : (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) * T = T := by
    rw [hT']
    ext ⟨a, y'⟩ y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases h : y' = y
    · subst h
      simp only [ite_true, mul_one]
      rw [← key a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single y']
      · simp
      · intro b' _ hb'
        simp [Ne.symm hb']
      · simp
    · simp only [h, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y'' _ => ?_
      by_cases h' : y' = y''
      · subst h'
        simp [h]
      · simp [h']
  rw [← hT]
  exact plain

/-- The carrier twist fixes the unit tensor: the adjoint unit tensor times the twist matrix is the
    adjoint unit tensor. -/
theorem carrierTwist_adj_unitTensor :
    (unitTensor R hV hp P pP)ᴴ * (carrierTwist R hV hp h_vv g P pP).U = (unitTensor R hV hp P pP)ᴴ := by
  have h : (carrierTwist R hV hp h_vv g P pP).Uᴴ * unitTensor R hV hp P pP = unitTensor R hV hp P pP := by
    conv_lhs => rw [← carrierTwist_unitTensor R hV hp h_vv g P pP]
    rw [← Matrix.mul_assoc, (carrierTwist R hV hp h_vv g P pP).adj_mul, Matrix.one_mul]
  have h' := congrArg conjTranspose h
  rwa [conjTranspose_mul, conjTranspose_conjTranspose] at h'

variable {Z Z' : BimCat (cornerRefFrobenius hV)} (u : TwistIso (cornerSlotAut R hV h_vv g) Z Z')

/-- **The left free presentation map carries the twisted unitary to the identity of `Y`.** -/
theorem presentMap_twist :
    presentMap R hV hp P Z' pP * ((carrierTwist R hV hp h_vv g P pP).U ⊗ₖ u.U) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ u.U) * presentMap R hV hp P Z pP := by
  have hb := (carrierTwist R hV hp h_vv g P pP).balancing_comm u (cornerRefFrobenius hV).toSeparability
  simp only [presentMap]
  rw [Matrix.mul_assoc, ← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [conjTranspose_kronecker, conjTranspose_one]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, carrierTwist_adj_unitTensor R hV hp h_vv g P pP, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- **The left free presentation carries the twisted unitary of `F(P) ⊗_K Z` to `1 ⊗ u`.** -/
theorem presentLeft_twist :
    presentLeft R hV hp P Z' pP *
        BimCat.tmat (M := FO R hV hp P pP) (M' := FO R hV hp P pP) (N := Z) (N' := Z')
          (carrierTwist R hV hp h_vv g P pP).U u.U =
      ((1 : Matrix Y Y ℂ) ⊗ₖ u.U) * presentLeft R hV hp P Z pP := by
  have hS : presentMap R hV hp P Z' pP *
      (FO R hV hp P pP).bim.balancing Z'.bim (cornerRefFrobenius hV).toSeparability =
        presentMap R hV hp P Z' pP :=
    (FO R hV hp P pP).bim.mul_balancing_of_balanced Z'.bim _ _ (presentMap_balanced R hV hp P Z' pP)
  unfold presentLeft BimCat.tmat
  calc presentMap R hV hp P Z' pP * (BimCat.bc (FO R hV hp P pP) Z').E *
        ((BimCat.bc (FO R hV hp P pP) Z').Eᴴ * ((carrierTwist R hV hp h_vv g P pP).U ⊗ₖ u.U) *
          (BimCat.bc (FO R hV hp P pP) Z).E)
      = presentMap R hV hp P Z' pP * ((BimCat.bc (FO R hV hp P pP) Z').E * (BimCat.bc (FO R hV hp P pP) Z').Eᴴ) *
          ((carrierTwist R hV hp h_vv g P pP).U ⊗ₖ u.U) * (BimCat.bc (FO R hV hp P pP) Z).E := by
        simp only [Matrix.mul_assoc]
    _ = presentMap R hV hp P Z' pP * ((carrierTwist R hV hp h_vv g P pP).U ⊗ₖ u.U) *
          (BimCat.bc (FO R hV hp P pP) Z).E := by
        rw [(BimCat.bc (FO R hV hp P pP) Z').range, hS]
    _ = _ := by
        rw [presentMap_twist R hV hp h_vv g P pP u]
        simp only [Matrix.mul_assoc]

/-- **The right free presentation map carries the twisted unitary to the identity of `Y`.** -/
theorem presentMapR_twist :
    presentMapR R hV hp P Z' pP * (u.U ⊗ₖ (carrierTwist R hV hp h_vv g P pP).U) =
      (u.U ⊗ₖ (1 : Matrix Y Y ℂ)) * presentMapR R hV hp P Z pP := by
  have hb := u.balancing_comm (carrierTwist R hV hp h_vv g P pP) (cornerRefFrobenius hV).toSeparability
  simp only [presentMapR]
  rw [Matrix.mul_assoc, ← hb, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  simp only [conjTranspose_kronecker, conjTranspose_one]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, carrierTwist_adj_unitTensor R hV hp h_vv g P pP, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- **The right free presentation carries the twisted unitary of `Z ⊗_K F(P)` to `u ⊗ 1`.** -/
theorem presentRight_twist :
    presentRight R hV hp P Z' pP *
        BimCat.tmat (M := Z) (M' := Z') (N := FO R hV hp P pP) (N' := FO R hV hp P pP) u.U
          (carrierTwist R hV hp h_vv g P pP).U =
      (u.U ⊗ₖ (1 : Matrix Y Y ℂ)) * presentRight R hV hp P Z pP := by
  have hS : presentMapR R hV hp P Z' pP *
      Z'.bim.balancing (FO R hV hp P pP).bim (cornerRefFrobenius hV).toSeparability =
        presentMapR R hV hp P Z' pP :=
    Z'.bim.mul_balancing_of_balanced (FO R hV hp P pP).bim _ _ (presentMapR_balanced R hV hp P Z' pP)
  unfold presentRight BimCat.tmat
  calc presentMapR R hV hp P Z' pP * (BimCat.bc Z' (FO R hV hp P pP)).E *
        ((BimCat.bc Z' (FO R hV hp P pP)).Eᴴ * (u.U ⊗ₖ (carrierTwist R hV hp h_vv g P pP).U) *
          (BimCat.bc Z (FO R hV hp P pP)).E)
      = presentMapR R hV hp P Z' pP * ((BimCat.bc Z' (FO R hV hp P pP)).E * (BimCat.bc Z' (FO R hV hp P pP)).Eᴴ) *
          (u.U ⊗ₖ (carrierTwist R hV hp h_vv g P pP).U) * (BimCat.bc Z (FO R hV hp P pP)).E := by
        simp only [Matrix.mul_assoc]
    _ = presentMapR R hV hp P Z' pP * (u.U ⊗ₖ (carrierTwist R hV hp h_vv g P pP).U) *
          (BimCat.bc Z (FO R hV hp P pP)).E := by
        rw [(BimCat.bc Z' (FO R hV hp P pP)).range, hS]
    _ = _ := by
        rw [presentMapR_twist R hV hp h_vv g P pP u]
        simp only [Matrix.mul_assoc]

variable {D₁ D₂ : BimCat (cornerRefFrobenius hV)} (uD : TwistIso (cornerSlotAut R hV h_vv g) D₁ D₂)
  (ι₁ : D₁ ⟶ FO R hV hp P pP) (ι₂ : D₂ ⟶ FO R hV hp P pP)
  (hι : (carrierTwist R hV hp h_vv g P pP).U * BimCat.mat ι₁ = BimCat.mat ι₂ * uD.U)

include hι in
/-- **The free presentation of a cut carries the twisted unitary of `D ⊗_K Z` to `1 ⊗ u`**, for a cut `ι` intertwined
by the twisted unitaries. -/
theorem presentCut_twist :
    presentCut R hV hp P Z' pP ι₂ * BimCat.tmat (M := D₁) (M' := D₂) (N := Z) (N' := Z') uD.U u.U =
      ((1 : Matrix Y Y ℂ) ⊗ₖ u.U) * presentCut R hV hp P Z pP ι₁ := by
  have hw : BimCat.tmat (M := FO R hV hp P pP) (M' := FO R hV hp P pP) (N := Z) (N' := Z')
        (carrierTwist R hV hp h_vv g P pP).U u.U *
      BimCat.tmat (M := D₁) (M' := FO R hV hp P pP) (N := Z) (N' := Z) (BimCat.mat ι₁)
        (1 : Matrix Z.bim.ι Z.bim.ι ℂ) =
      BimCat.tmat (M := D₂) (M' := FO R hV hp P pP) (N := Z') (N' := Z') (BimCat.mat ι₂)
          (1 : Matrix Z'.bim.ι Z'.bim.ι ℂ) *
        BimCat.tmat (M := D₁) (M' := D₂) (N := Z) (N' := Z') uD.U u.U :=
    TwistIso.tensorHom_comm uD (carrierTwist R hV hp h_vv g P pP) u u (f := ι₁) (f' := ι₂) (g := 𝟙 Z)
      (g' := 𝟙 Z') hι (by rw [BimCat.mat_id, BimCat.mat_id, Matrix.mul_one, Matrix.one_mul])
  unfold presentCut
  rw [Matrix.mul_assoc, ← hw, ← Matrix.mul_assoc, presentLeft_twist R hV hp h_vv g P pP u, Matrix.mul_assoc]

include hι in
/-- **The right free presentation of a cut carries the twisted unitary of `Z ⊗_K D` to `u ⊗ 1`.** -/
theorem presentCutRight_twist :
    presentCutRight R hV hp P Z' pP ι₂ * BimCat.tmat (M := Z) (M' := Z') (N := D₁) (N' := D₂) u.U uD.U =
      (u.U ⊗ₖ (1 : Matrix Y Y ℂ)) * presentCutRight R hV hp P Z pP ι₁ := by
  have hw : BimCat.tmat (M := Z) (M' := Z') (N := FO R hV hp P pP) (N' := FO R hV hp P pP) u.U
        (carrierTwist R hV hp h_vv g P pP).U *
      BimCat.tmat (M := Z) (M' := Z) (N := D₁) (N' := FO R hV hp P pP) (1 : Matrix Z.bim.ι Z.bim.ι ℂ)
        (BimCat.mat ι₁) =
      BimCat.tmat (M := Z') (M' := Z') (N := D₂) (N' := FO R hV hp P pP) (1 : Matrix Z'.bim.ι Z'.bim.ι ℂ)
          (BimCat.mat ι₂) *
        BimCat.tmat (M := Z) (M' := Z') (N := D₁) (N' := D₂) u.U uD.U :=
    TwistIso.tensorHom_comm u u uD (carrierTwist R hV hp h_vv g P pP) (f := 𝟙 Z) (f' := 𝟙 Z') (g := ι₁)
      (g' := ι₂) (by rw [BimCat.mat_id, BimCat.mat_id, Matrix.mul_one, Matrix.one_mul]) hι
  unfold presentCutRight
  rw [Matrix.mul_assoc, ← hw, ← Matrix.mul_assoc, presentRight_twist R hV hp h_vv g P pP u, Matrix.mul_assoc]

variable {M₁ M₂ X₁ X₂ A₁ A₂ H₁ H₂ : BimCat (cornerRefFrobenius hV)}
  (uM : TwistIso (cornerSlotAut R hV h_vv g) M₁ M₂) (uX : TwistIso (cornerSlotAut R hV h_vv g) X₁ X₂)
  (uA : TwistIso (cornerSlotAut R hV h_vv g) A₁ A₂) (uH : TwistIso (cornerSlotAut R hV h_vv g) H₁ H₂)

include hι in
/-- **The left padded presentation carries the twisted unitary of `(M ⊗ (X ⊗ A)) ⊗ H` to the identity of `Y`
tensored with the twisted unitary of `(M ⊗ A) ⊗ H`**, for a Morita factor `χ` intertwined by the twisted unitaries. -/
theorem padPresentL_twist (χ₁ : D₁ ⊗ M₁ ⟶ M₁ ⊗ X₁) (χ₂ : D₂ ⊗ M₂ ⟶ M₂ ⊗ X₂)
    (hχ : (uM.tensor uX).U * BimCat.mat χ₁ = BimCat.mat χ₂ * (uD.tensor uM).U) :
    padPresentL R hV hp P pP ι₂ χ₂ A₂ H₂ * ((uM.tensor (uX.tensor uA)).tensor uH).U =
      ((1 : Matrix Y Y ℂ) ⊗ₖ ((uM.tensor uA).tensor uH).U) * padPresentL R hV hp P pP ι₁ χ₁ A₁ H₁ := by
  have hplm : BimCat.tmat (M := D₁) (M' := D₂) (N := (M₁ ⊗ A₁) ⊗ H₁) (N' := (M₂ ⊗ A₂) ⊗ H₂) uD.U
        ((uM.tensor uA).tensor uH).U * padMatL (padLeftMap BimCat.bimMonoidalDagger χ₁ A₁ H₁) =
      padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ A₂ H₂) * ((uM.tensor (uX.tensor uA)).tensor uH).U :=
    (padLeftMap Twisted.monoidalDagger
      (⟨χ₁, χ₂, hχ⟩ : (⟨D₁, D₂, uD⟩ : Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) ⊗ ⟨M₁, M₂, uM⟩ ⟶
        (⟨M₁, M₂, uM⟩ : Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) ⊗ ⟨X₁, X₂, uX⟩)
      ⟨A₁, A₂, uA⟩ ⟨H₁, H₂, uH⟩).comm
  have hc := presentCut_twist R hV hp h_vv g P pP (Z := (M₁ ⊗ A₁) ⊗ H₁) (Z' := (M₂ ⊗ A₂) ⊗ H₂)
    ((uM.tensor uA).tensor uH) uD ι₁ ι₂ hι
  change presentCut R hV hp P ((M₂ ⊗ A₂) ⊗ H₂) pP ι₂ * padMatL (padLeftMap BimCat.bimMonoidalDagger χ₂ A₂ H₂) *
      ((uM.tensor (uX.tensor uA)).tensor uH).U =
    ((1 : Matrix Y Y ℂ) ⊗ₖ ((uM.tensor uA).tensor uH).U) *
      (presentCut R hV hp P ((M₁ ⊗ A₁) ⊗ H₁) pP ι₁ * padMatL (padLeftMap BimCat.bimMonoidalDagger χ₁ A₁ H₁))
  rw [Matrix.mul_assoc, ← hplm, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]

include hι in
/-- **The right padded presentation carries the twisted unitary of `(M ⊗ (A ⊗ X)) ⊗ H` to the twisted unitary of
`(M ⊗ A) ⊗ H` tensored with the identity of `Y`**, for a mate `χ'` intertwined by the twisted unitaries. -/
theorem padPresentR_twist (χ'₁ : H₁ ⊗ D₁ ⟶ X₁ ⊗ H₁) (χ'₂ : H₂ ⊗ D₂ ⟶ X₂ ⊗ H₂)
    (hχ' : (uX.tensor uH).U * BimCat.mat χ'₁ = BimCat.mat χ'₂ * (uH.tensor uD).U) :
    padPresentR R hV hp P pP ι₂ χ'₂ M₂ A₂ * ((uM.tensor (uA.tensor uX)).tensor uH).U =
      (((uM.tensor uA).tensor uH).U ⊗ₖ (1 : Matrix Y Y ℂ)) * padPresentR R hV hp P pP ι₁ χ'₁ M₁ A₁ := by
  have hprm : BimCat.tmat (M := (M₁ ⊗ A₁) ⊗ H₁) (M' := (M₂ ⊗ A₂) ⊗ H₂) (N := D₁) (N' := D₂)
        ((uM.tensor uA).tensor uH).U uD.U * padMatR (padRightMap BimCat.bimMonoidalDagger χ'₁ M₁ A₁) =
      padMatR (padRightMap BimCat.bimMonoidalDagger χ'₂ M₂ A₂) * ((uM.tensor (uA.tensor uX)).tensor uH).U :=
    (padRightMap Twisted.monoidalDagger
      (⟨χ'₁, χ'₂, hχ'⟩ : (⟨H₁, H₂, uH⟩ : Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) ⊗ ⟨D₁, D₂, uD⟩ ⟶
        (⟨X₁, X₂, uX⟩ : Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) ⊗ ⟨H₁, H₂, uH⟩)
      ⟨M₁, M₂, uM⟩ ⟨A₁, A₂, uA⟩).comm
  have hc := presentCutRight_twist R hV hp h_vv g P pP (Z := (M₁ ⊗ A₁) ⊗ H₁) (Z' := (M₂ ⊗ A₂) ⊗ H₂)
    ((uM.tensor uA).tensor uH) uD ι₁ ι₂ hι
  change presentCutRight R hV hp P ((M₂ ⊗ A₂) ⊗ H₂) pP ι₂ *
      padMatR (padRightMap BimCat.bimMonoidalDagger χ'₂ M₂ A₂) * ((uM.tensor (uA.tensor uX)).tensor uH).U =
    (((uM.tensor uA).tensor uH).U ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (presentCutRight R hV hp P ((M₁ ⊗ A₁) ⊗ H₁) pP ι₁ * padMatR (padRightMap BimCat.bimMonoidalDagger χ'₁ M₁ A₁))
  rw [Matrix.mul_assoc, ← hprm, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine
