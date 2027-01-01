module

public import SymPlGH.Evaluation.Odd.Fine.TwistCarrier
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostOpen

@[expose] public section

attribute [local simp] Function.swap

/-!
# Twisted unitary parts, duals and the host map of a cut (Section 44)

Lemma 13.27, Section 15 (the host map
`s = (ι ⊗ jd) Φ F(G)^*` of the cut endomorphisms).

* `sqrt_conj_isometry`: `√(u G u*) = u √G u*` for an isometry `u` and `G ≥ 0` (uniqueness of the positive square
  root);
* `TwistIso.polarHom_comm`, `Twisted.polar`: the unitary part `f |f|⁻¹` of an isomorphism is natural for twisted
  unitaries, so isomorphisms of twisted correspondences have twisted unitary parts;
* `Twisted.conjHom`, `Twisted.dualPairing`: the conjugate maps of the genuine duals and the exact pairing of a twisted
  correspondence with its genuine dual;
* `Fine.twistUnitIso`, `twistCarrierTensorIso`, `twistCarrierPairing`: on the opened carriers under the slot action,
  the unit comparison (the opened seed of the unit carrier is fixed), the tensor comparison and the opened pairing of
  two carriers;
* `Fine.twistDualCarrierHom`, `twistDualCut`, `twistHostMap`: **the unitary `F(P)ᵛ ≅ F(Q)`, the dual of the cut wire
  and the host map of the cut, as maps of twisted correspondences**, the cuts taken at central projections `z` and
  `a(z)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite

section Sqrt

open scoped MatrixOrder ComplexOrder

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The square root commutes with conjugation by an isometry**: `√(u G u*) = u √G u*` for `u* u = 1`, `G ≥ 0`. -/
theorem sqrt_conj_isometry (u : Matrix m n ℂ) (hu : uᴴ * u = 1) {G : Matrix n n ℂ} (hG : 0 ≤ G) :
    CFC.sqrt (u * G * uᴴ) = u * CFC.sqrt G * uᴴ := by
  refine CFC.sqrt_unique ?_ ?_
  · calc u * CFC.sqrt G * uᴴ * (u * CFC.sqrt G * uᴴ) = u * (CFC.sqrt G * (uᴴ * u) * CFC.sqrt G) * uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = u * G * uᴴ := by rw [hu, Matrix.mul_one, CFC.sqrt_mul_sqrt_self G hG]
  · exact Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).mul_mul_conjTranspose_same u)

end Sqrt

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

namespace BimCat

namespace TwistIso

variable {X₁ Y₁ X₂ Y₂ : BimCat F}

/-- The matrix of a twisted isomorphism is an isometry: its adjoint cancels it. -/
theorem adj_mul_cancel (u : TwistIso a X₁ X₂) {κ : Type} (Z : Matrix X₁.bim.ι κ ℂ) : u.Uᴴ * (u.U * Z) = Z := by
  rw [← Matrix.mul_assoc, u.adj_mul, Matrix.one_mul]

/-- **The unitary part of an isomorphism is natural for twisted unitaries**: `v f₁ = f₂ u` and `u f₁⁻¹ = f₂⁻¹ v`
give `v u₁ = u₂ u` for the unitary parts `uᵢ = fᵢ |fᵢ|⁻¹` (`|f₂| = u |f₁| u*` by the uniqueness of square roots). -/
theorem polarHom_comm (u : TwistIso a X₁ X₂) (v : TwistIso a Y₁ Y₂) (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
    (h : v.U * mat e₁.hom = mat e₂.hom * u.U) (h' : u.U * mat e₁.inv = mat e₂.inv * v.U) :
    v.U * mat (polarHom e₁) = mat (polarHom e₂) * u.U := by
  have E : mat e₂.hom = v.U * mat e₁.hom * u.Uᴴ := by
    rw [h, Matrix.mul_assoc, u.mul_adj, Matrix.mul_one]
  have Ei : mat e₂.inv = u.U * mat e₁.inv * v.Uᴴ := by
    rw [h', Matrix.mul_assoc, v.mul_adj, Matrix.mul_one]
  have G : mat (polarGram e₂) = u.U * mat (polarGram e₁) * u.Uᴴ := by
    simp only [mat_comp, mat_adj]
    rw [E, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, adj_mul_cancel]
  have GI : mat (polarGramInv e₂) = u.U * mat (polarGramInv e₁) * u.Uᴴ := by
    simp only [mat_comp, mat_adj]
    rw [Ei, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, adj_mul_cancel]
  have S : polarSqrt e₂ = u.U * polarSqrt e₁ * u.Uᴴ := by
    unfold polarSqrt
    rw [G]
    exact sqrt_conj_isometry u.U u.adj_mul (polarGram_nonneg e₁)
  rw [mat_polarHom, mat_polarHom]
  unfold polarSqrtInv
  rw [S, GI, E]
  simp only [Matrix.mul_assoc, adj_mul_cancel, u.adj_mul, Matrix.mul_one]

end TwistIso

namespace Twisted

variable {X Y : Twisted F a}

/-- The first components of an isomorphism of twisted correspondences. -/
def isoFst (e : X ≅ Y) : X.fst ≅ Y.fst where
  hom := e.hom.fst
  inv := e.inv.fst
  hom_inv_id := congrArg Hom.fst e.hom_inv_id
  inv_hom_id := congrArg Hom.fst e.inv_hom_id

/-- The second components of an isomorphism of twisted correspondences. -/
def isoSnd (e : X ≅ Y) : X.snd ≅ Y.snd where
  hom := e.hom.snd
  inv := e.inv.snd
  hom_inv_id := congrArg Hom.snd e.hom_inv_id
  inv_hom_id := congrArg Hom.snd e.inv_hom_id

/-- **The unitary part of an isomorphism of twisted correspondences**: the unitary parts of the components. -/
def polar (e : X ≅ Y) : X ⟶ Y :=
  ⟨polarHom (isoFst e), polarHom (isoSnd e),
    TwistIso.polarHom_comm X.u Y.u (isoFst e) (isoSnd e) e.hom.comm e.inv.comm⟩

/-- **The conjugate of a map of twisted correspondences**, on the genuine duals. -/
def conjHom (f : X ⟶ Y) : dual X ⟶ dual Y :=
  ⟨BimCat.conjHom f.fst, BimCat.conjHom f.snd, by
    change Y.u.Uᴴᵀ * (mat f.fst)ᴴᵀ = (mat f.snd)ᴴᵀ * X.u.Uᴴᵀ
    rw [← transpose_mul, ← transpose_mul, ← conjTranspose_mul, ← conjTranspose_mul, f.comm]⟩

/-- **The genuine dual of a twisted correspondence is an exact pairing**, componentwise. -/
@[instance_reducible] def dualPairing (X : Twisted F a) : ExactPairing X (dual X) where
  coevaluation' := dualCoev X
  evaluation' := dualEv X
  coevaluation_evaluation' := Hom.ext (BimCat.dualPairing X.fst).coevaluation_evaluation'
    (BimCat.dualPairing X.snd).coevaluation_evaluation'
  evaluation_coevaluation' := Hom.ext (BimCat.dualPairing X.fst).evaluation_coevaluation'
    (BimCat.dualPairing X.snd).evaluation_coevaluation'

end Twisted

end BimCat

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (h_vv : V * Vᴴ = 1)
  (g : SlotPerm (F.slotCount sort))

section Unit

/-- **The slot action fixes the opened seed vectors** `(Vᴴ η) ⊗ w`: `α_g η = η`. -/
theorem carrierTwist_seedVec {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (pP : CPass R V P)
    (w : Matrix Y Unit ℂ) :
    (carrierTwist R hV hp h_vv g P pP).U * (carrierData R P hV hp pP).seedVec w =
      (carrierData R P hV hp pP).seedVec w := by
  have e : cornerSlotMat R V g * (Vᴴ * R.unitCol) = Vᴴ * R.unitCol := by
    unfold cornerSlotMat
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, h_vv, Matrix.one_mul, Matrix.mul_assoc, slotAct_unit R g]
  have key : (cornerSlotMat R V g ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Vᴴ * R.unitCol) ⊗ₖ w) = (Vᴴ * R.unitCol) ⊗ₖ w := by
    rw [← mul_kronecker_mul, Matrix.one_mul, e]
  exact (OpenedCarrierData.mul_seedCol (carrierData R P hV hp pP) w (carrierTwist R hV hp h_vv g P pP).U).trans
    (congrArg (fun M => M.submatrix id (fun _ : Unit => ((), ()))) key)

/-- The opened seed of the unit carrier as a map of twisted correspondences. -/
def twistUnitSeed (pU : CPass R V (CodeFamily.Carrier.unitC F)) :
    𝟙_ (Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) ⟶
      twistCarrier R hV hp h_vv g (CodeFamily.Carrier.unitC F) pU :=
  Twisted.seed (twistCarrier R hV hp h_vv g (CodeFamily.Carrier.unitC F) pU)
    ((carrierData R (CodeFamily.Carrier.unitC F) hV hp pU).seedVec (1 : Matrix Unit Unit ℂ))
    ((carrierData R (CodeFamily.Carrier.unitC F) hV hp pU).seedVec (1 : Matrix Unit Unit ℂ))
    (OpenedCarrierData.seedVec_central (compPass_unitC_passesLiterally R hV hp pU))
    (OpenedCarrierData.seedVec_central (compPass_unitC_passesLiterally R hV hp pU))
    (carrierTwist_seedVec R hV hp h_vv g _ pU (1 : Matrix Unit Unit ℂ))

/-- **The unit comparison `𝟙 ≅ F(ℂ)` as an isomorphism of twisted correspondences.** -/
def twistUnitIso (pU : CPass R V (CodeFamily.Carrier.unitC F)) :
    𝟙_ (Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) ≅
      twistCarrier R hV hp h_vv g (CodeFamily.Carrier.unitC F) pU where
  hom := twistUnitSeed R hV hp h_vv g pU
  inv := Twisted.Hom.adj (twistUnitSeed R hV hp h_vv g pU)
  hom_inv_id := Twisted.Hom.ext (unitCarrierIso R hV hp pU).hom_inv_id (unitCarrierIso R hV hp pU).hom_inv_id
  inv_hom_id := Twisted.Hom.ext (unitCarrierIso R hV hp pU).inv_hom_id (unitCarrierIso R hV hp pU).inv_hom_id

/-- **The tensor comparison `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` as an isomorphism of twisted correspondences.** -/
def twistCarrierTensorIso {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] (P : F.Carrier Y)
    (Q : F.Carrier Z) (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q)) :
    twistCarrier R hV hp h_vv g P pP ⊗ twistCarrier R hV hp h_vv g Q pQ ≅
      twistCarrier R hV hp h_vv g (P.tensor Q) pPQ :=
  Twisted.isoOfUnitary (twistCarrierTensor R hV hp h_vv g P Q pP pQ pPQ)
    (carrierTensorIso R P Q hV hp pP pQ pPQ).hom_inv_id (carrierTensorIso R P Q hV hp pP pQ pPQ).inv_hom_id
    (carrierTensorIso R P Q hV hp pP pQ pPQ).hom_inv_id (carrierTensorIso R P Q hV hp pP pQ pPQ).inv_hom_id

end Unit

section Pairing

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (P : F.Carrier Y) (Q : F.Carrier Y')
  {capM : Matrix Unit (Y' × Y) ℂ} {cupM : Matrix (Y × Y') Unit ℂ}
  (hcap : CodeFamily.Carrier.Hom (Q.tensor P) (CodeFamily.Carrier.unitC F) capM)
  (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) cupM)
  (pP : CPass R V P) (pQ : CPass R V Q) (pU : CPass R V (CodeFamily.Carrier.unitC F))
  (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P))
  (pUP : CPass R V ((CodeFamily.Carrier.unitC F).tensor P)) (pPU : CPass R V (P.tensor (CodeFamily.Carrier.unitC F)))
  (pUQ : CPass R V ((CodeFamily.Carrier.unitC F).tensor Q)) (pQU : CPass R V (Q.tensor (CodeFamily.Carrier.unitC F)))
  (pPQ_P : CPass R V ((P.tensor Q).tensor P)) (pP_QP : CPass R V (P.tensor (Q.tensor P)))
  (pQP_Q : CPass R V ((Q.tensor P).tensor Q)) (pQ_PQ : CPass R V (Q.tensor (P.tensor Q)))
  (snakeL : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1)
  (snakeR : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1)

/-- The opened cup of two carriers as a map of twisted correspondences. -/
def twistCarrierCoev : 𝟙_ (Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) ⟶
    twistCarrier R hV hp h_vv g P pP ⊗ twistCarrier R hV hp h_vv g Q pQ :=
  (twistUnitIso R hV hp h_vv g pU).hom ≫ twistCarrierHom R hV hp h_vv g hcup pU pPQ ≫
    (twistCarrierTensorIso R hV hp h_vv g P Q pP pQ pPQ).inv

/-- The opened cap of two carriers as a map of twisted correspondences. -/
def twistCarrierEv : twistCarrier R hV hp h_vv g Q pQ ⊗ twistCarrier R hV hp h_vv g P pP ⟶
    𝟙_ (Twisted (cornerRefFrobenius hV) (cornerSlotAut R hV h_vv g)) :=
  (twistCarrierTensorIso R hV hp h_vv g Q P pQ pP pQP).hom ≫ twistCarrierHom R hV hp h_vv g hcap pQP pU ≫
    (twistUnitIso R hV hp h_vv g pU).inv

include pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR in
/-- **The opened pairing of two carriers as an exact pairing of twisted correspondences.** -/
@[instance_reducible] def twistCarrierPairing :
    ExactPairing (twistCarrier R hV hp h_vv g P pP) (twistCarrier R hV hp h_vv g Q pQ) where
  coevaluation' := twistCarrierCoev R hV hp h_vv g P Q hcup pP pQ pU pPQ
  evaluation' := twistCarrierEv R hV hp h_vv g P Q hcap pP pQ pU pQP
  coevaluation_evaluation' := Twisted.Hom.ext
    (carrier_zigzag_right R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUQ pQU pQP_Q pQ_PQ snakeR)
    (carrier_zigzag_right R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUQ pQU pQP_Q pQ_PQ snakeR)
  evaluation_coevaluation' := Twisted.Hom.ext
    (carrier_zigzag_left R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pPQ_P pP_QP snakeL)
    (carrier_zigzag_left R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pPQ_P pP_QP snakeL)

/-- **The unitary `F(P)ᵛ ≅ F(Q)` as a map of twisted correspondences**: the unitary part of the comparison of the
genuine dual with the opened pairing. -/
def twistDualCarrierHom :
    Twisted.dual (twistCarrier R hV hp h_vv g P pP) ⟶ twistCarrier R hV hp h_vv g Q pQ :=
  Twisted.polar (rightDualIso (Twisted.dualPairing (twistCarrier R hV hp h_vv g P pP))
    (twistCarrierPairing R hV hp h_vv g P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR))

variable (z z' : cornerAlg hV) (hz : ∀ a, z * a = a * z) (hz' : ∀ a, z' * a = a * z')
  (hzz : cornerSlotAut R hV h_vv g z = z') (hidem : z * z = z) (hidem' : z' * z' = z') (hstar : star z = z)
  (hstar' : star z' = z')

/-- **The dual of the cut wire as a map of twisted correspondences**, the cuts at `z` and `z' = a(z)`. -/
def twistDualCut :
    Twisted.dual (Twisted.cut (twistCarrier R hV hp h_vv g P pP) z z' hz hz' hzz hidem hidem' hstar hstar') ⟶
      twistCarrier R hV hp h_vv g Q pQ :=
  Twisted.conjHom (Twisted.cutι (twistCarrier R hV hp h_vv g P pP) z z' hz hz' hzz hidem hidem' hstar hstar') ≫
    twistDualCarrierHom R hV hp h_vv g P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR

variable {Y'' : Type} [Fintype Y''] [DecidableEq Y''] (H : F.Carrier Y'')
  {G : Matrix (Y × Y') Y'' ℂ} (hG : CodeFamily.Carrier.Hom H (P.tensor Q) G) (pH : CPass R V H)

/-- **The host map `s = (ι ⊗ jd) Φ F(G)^*` of a cut as a map of twisted correspondences** (Section 15). -/
def twistHostMap :
    Twisted.cut (twistCarrier R hV hp h_vv g P pP) z z' hz hz' hzz hidem hidem' hstar hstar' ⊗
        Twisted.dual (Twisted.cut (twistCarrier R hV hp h_vv g P pP) z z' hz hz' hzz hidem hidem' hstar hstar') ⟶
      twistCarrier R hV hp h_vv g H pH :=
  ((Twisted.cutι (twistCarrier R hV hp h_vv g P pP) z z' hz hz' hzz hidem hidem' hstar hstar' ⊗ₘ
      twistDualCut R hV hp h_vv g P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR z z' hz hz' hzz hidem hidem' hstar hstar') ≫
    (twistCarrierTensorIso R hV hp h_vv g P Q pP pQ pPQ).hom) ≫
    Twisted.Hom.adj (twistCarrierHom R hV hp h_vv g hG pH pPQ)

end Pairing

end SymPlGH.Evaluation.Odd.Fine
