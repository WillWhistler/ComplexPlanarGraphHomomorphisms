module

public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary
public import SymPlGH.Evaluation.Odd.Fine.LetterProduct
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host isometry of the cut endomorphisms at a passing component (Section 15)

Section 15 (`F(Z_R)` is the sum over the right positions `j` of the
`E_(z^R_j)`; `E_p = M Mᵛ` with `d = c⁻¹ ev_M` and unit `c coev_M`).

At a passing component, for `W = F(V)`, `Wᵛ = F(Vᵛ)`, the cut wire `M = pW` with its dual
`jd : Mᵛ → F(Vᵛ)`, a host carrier `H` with an isometric chart `G : H → V ⊗ Vᵛ` natural for the codes,
`s := (ι ⊗ jd) Φ F(G)* : M ⊗ Mᵛ → F(H)`:

* `dualCoev_conj`: the genuine coevaluation is natural for isometries, `coev_W (ι* ⊗ ῑ*) = coev_M`;
* `hostS_unit`: if the chart sends the unit of `H` to `c` times the identity of `V`, the unit of the
  host goes to the unit `c coev_M` of `E_p`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- Applying `Aᴴ ⊗ Aᵀ` to the family columns of `l` gives the family columns of the conjugates `Aᴴ
    lⱼ A`. -/
theorem kron_conj_mul_famCols {ι κ n : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ)
    (l : n → Matrix ι ι ℂ) :
    (Aᴴ ⊗ₖ Aᵀ) * famCols l = famCols (fun j => Aᴴ * l j * A) := by
  ext ⟨s, t⟩ j
  simp only [famCols_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring
/-- Multiplying the family rows of `r` by `(Aᴴ)ᵀ ⊗ A` gives the family rows of the conjugates `Aᴴ
    rᵢ A`. -/
theorem famRows_mul_kron_conj {ι κ n : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ)
    (r : n → Matrix ι ι ℂ) :
    famRows r * ((Aᴴ)ᵀ ⊗ₖ A) = famRows (fun i => Aᴴ * r i * A) := by
  ext i ⟨s, t⟩
  simp only [famRows_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    transpose_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun s' _ => ?_
  ring

/-- The adjoint of the transpose of `Aᴴ` is `Aᵀ`. -/
theorem conjT_transpose_conjT {ι κ : Type} (A : Matrix ι κ ℂ) : ((Aᴴ)ᵀ)ᴴ = Aᵀ := by
  ext i j; simp

/-- `ι* ⊗ ῑ*` on the coordinates of `W ⊗ Wᵛ`. -/
def conjKronCoev {M W : BimCat F} (ι : M ⟶ W) :
    Matrix (M.bim.ι × (dualObj M).bim.ι) (W.bim.ι × (dualObj W).bim.ι) ℂ :=
  (mat (M := M) (N := W) ι)ᴴ ⊗ₖ (mat (M := M) (N := W) ι)ᵀ

/-- `ῑ ⊗ ι` on the coordinates of `Mᵛ ⊗ M`. -/
def conjKronEv {M W : BimCat F} (ι : M ⟶ W) :
    Matrix ((dualObj W).bim.ι × W.bim.ι) ((dualObj M).bim.ι × M.bim.ι) ℂ :=
  ((mat (M := M) (N := W) ι)ᴴ)ᵀ ⊗ₖ mat (M := M) (N := W) ι

/-- For an isometric morphism `ι`, the matrix of its adjoint is the adjoint of its matrix. -/
theorem adj_iso_mat {M W : BimCat F} (ι : M ⟶ W) (hι : ι ≫ adj ι = 𝟙 M) :
    (mat (M := M) (N := W) ι)ᴴ * mat ι = 1 := by
  have := congrArg mat hι; rwa [mat_comp, mat_adj, mat_id] at this

/-- **The genuine coevaluation is natural for isometries of bimodules**:
`coev_W (ι* ⊗ ῑ*) = coev_M`. -/
theorem dualCoev_conj {M W : BimCat F} (ι : M ⟶ W) (hι : ι ≫ adj ι = 𝟙 M) :
    W.dualCoev ≫ (adj ι ⊗ₘ adj (conjHom ι)) = M.dualCoev := by
  have hi := adj_iso_mat ι hι
  have hl : ∀ b, (mat (M := M) (N := W) ι)ᴴ * W.bim.left b * mat ι = M.bim.left b := by
    intro b
    rw [Matrix.mul_assoc, ← ι.left_comm b, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  have hfam : conjKronCoev ι * coevFlatD W = coevFlatD M := by
    unfold conjKronCoev coevFlatD dualCoevFlat
    exact (kron_conj_mul_famCols (mat (M := M) (N := W) ι) _).trans (by simp only [hl])
  have hk : (mat (adj ι) ⊗ₖ mat (adj (conjHom ι)) :
      Matrix (M.bim.ι × (dualObj M).bim.ι) (W.bim.ι × (dualObj W).bim.ι) ℂ) = conjKronCoev ι := by
    unfold conjKronCoev
    rw [mat_adj, mat_adj, mat_conjHom]
    exact congrArg ((mat (M := M) (N := W) ι)ᴴ ⊗ₖ ·) (conjT_transpose_conjT _)
  apply mat_injective
  change (bc M (dualObj M)).Eᴴ * (mat (adj ι) ⊗ₖ mat (adj (conjHom ι))) * (bc W (dualObj W)).E *
    matCoev W = matCoev M
  rw [hk, Matrix.mul_assoc _ (bc W (dualObj W)).E, ← coevFlatD_eq, Matrix.mul_assoc, hfam,
    coevFlatD_eq, ← Matrix.mul_assoc, (bc M (dualObj M)).iso, Matrix.one_mul]

/-- **The genuine evaluation is natural for isometries of bimodules**:
`(ῑ ⊗ ι) ev_W = ev_M`. -/
theorem dualEv_conj {M W : BimCat F} (ι : M ⟶ W) (hι : ι ≫ adj ι = 𝟙 M) :
    (conjHom ι ⊗ₘ ι) ≫ W.dualEv = M.dualEv := by
  have hi := adj_iso_mat ι hι
  have hr : ∀ b, (mat (M := M) (N := W) ι)ᴴ * W.bim.right b * mat ι = M.bim.right b := by
    intro b
    rw [Matrix.mul_assoc, ← ι.right_comm b, ← Matrix.mul_assoc, hi, Matrix.one_mul]
  have hfam : evFlatD W * conjKronEv ι = evFlatD M := by
    unfold evFlatD dualEvFlat conjKronEv
    exact (famRows_mul_kron_conj (mat (M := M) (N := W) ι) _).trans (by simp only [hr])
  have hk : (mat (conjHom ι) ⊗ₖ mat (M := M) (N := W) ι :
      Matrix ((dualObj W).bim.ι × W.bim.ι) ((dualObj M).bim.ι × M.bim.ι) ℂ) = conjKronEv ι := rfl
  apply mat_injective
  change matEv W * ((bc (dualObj W) W).Eᴴ * (mat (conjHom ι) ⊗ₖ mat (M := M) (N := W) ι) * (bc (dualObj M) M).E) =
    matEv M
  rw [hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← evFlatD_eq, hfam, evFlatD_eq, Matrix.mul_assoc,
    (bc (dualObj M) M).iso, Matrix.mul_one]

end Chains.BimCat

namespace Fine.OpenedCarrierData

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

/-- Scalar multiples of passage-natural matrices are passage-natural. -/
theorem PassNatural.smul {D₁ D₂ : OpenedCarrierData laws std hV hp} {f : Matrix D₂.Y D₁.Y ℂ}
    (hf : PassNatural D₁ D₂ f) (c : ℂ) : PassNatural D₁ D₂ (c • f) := by
  unfold PassNatural at *
  rw [kronecker_smul, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, hf]

/-- The opened map of a scalar multiple is the scalar multiple. -/
theorem openedHom_smul {D₁ D₂ : OpenedCarrierData laws std hV hp} {f : Matrix D₂.Y D₁.Y ℂ}
    (hf : PassNatural D₁ D₂ f) (c : ℂ) :
    openedHom (c • f) (hf.smul c) = c • openedHom f hf := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_smul_bim, mat_openedHom, mat_openedHom, kronecker_smul]
  rfl

/-- A natural map after the opened unit, composed with a map whose matrix is a multiple of
another: `F(u) F(g) = c F(w)` when `g u = c w`. -/
theorem openedHom_comp_eq_smul {D₀ D₁ D₂ : OpenedCarrierData laws std hV hp}
    {u : Matrix D₁.Y D₀.Y ℂ} {g : Matrix D₂.Y D₁.Y ℂ} {w : Matrix D₂.Y D₀.Y ℂ}
    (hu : PassNatural D₀ D₁ u) (hg : PassNatural D₁ D₂ g) (hw : PassNatural D₀ D₂ w) (c : ℂ)
    (h : g * u = c • w) :
    openedHom u hu ≫ openedHom g hg = c • openedHom w hw := by
  rw [openedHom_comp, ← openedHom_smul hw c]
  exact openedHom_eq_of_eq _ _ h

end Fine.OpenedCarrierData

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (P : F.Carrier Y) (Q : F.Carrier Y')
  {capM : Matrix Unit (Y' × Y) ℂ} {cupM : Matrix (Y × Y') Unit ℂ}
  (hcap : CodeFamily.Carrier.Hom (Q.tensor P) (CodeFamily.Carrier.unitC F) capM)
  (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) cupM)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
  (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ))
  (pQP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor P) sort R.ι) (V * Vᴴ))


variable
  (pUP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor P) sort R.ι) (V * Vᴴ))
  (pPU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pUQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor Q) sort R.ι) (V * Vᴴ))
  (pQU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pPQ_P : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((P.tensor Q).tensor P) sort R.ι) (V * Vᴴ))
  (pP_QP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (Q.tensor P)) sort R.ι) (V * Vᴴ))
  (pQP_Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((Q.tensor P).tensor Q) sort R.ι) (V * Vᴴ))
  (pQ_PQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
  (snakeL : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1)
  (snakeR : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1)
  (hcapG : capM * capMᴴ = (Fintype.card Y : ℂ) • 1)
  (hcupG : cupMᴴ * cupM = (Fintype.card Y : ℂ) • 1)

  {Y'' : Type} [Fintype Y''] [DecidableEq Y''] (H : F.Carrier Y'')
  {g : Matrix (Y × Y') Y'' ℂ} (hG : CodeFamily.Carrier.Hom H (P.tensor Q) g)
  (pH : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass H sort R.ι) (V * Vᴴ))
  (z : cornerAlg hV) (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (hstar : star z = z)

/-- **The host map** `s = (ι ⊗ jd) Φ F(G)* : M ⊗ Mᵛ → F(H)` of Section 15. -/
abbrev hostMap :
    BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar ⊗
      BimCat.dualObj (BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar) ⟶
      (carrierData R H hV hp pH).letter :=
  BimCat.hostS (BimCat.cutι z hz _ hidem hstar)
    (dualCut R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR
      z hz hidem hstar)
    (carrierTensorIso R P Q hV hp pP pQ pPQ) (carrierHom R hV hp hG pH pPQ)

/-- The opening of an isometric carrier map is an isometry. -/
theorem carrierHom_iso_of (hgi : gᴴ * g = 1) :
    carrierHom R hV hp hG pH pPQ ≫ BimCat.adj (carrierHom R hV hp hG pH pPQ) = 𝟙 _ := by
  have h := OpenedCarrierData.openedHom_comp_adj (passNatural_of_hom R hV hp hG pH pPQ) 1
    (by rw [one_smul]; exact hgi)
  rw [one_smul] at h
  exact h

/-- **The range of the host map is the corner `p F(H)`** (Section 15). -/
theorem hostMap_range (hgi : gᴴ * g = 1)
    (hpZ : UnitCommutes (BimCat.centralUnit z hz) (carrierData R H hV hp pH).letter) :
    BimCat.adj (hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
        pQ_PQ snakeL snakeR H hG pH z hz hidem hstar) ≫
      hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR H hG pH z hz hidem hstar = unitLeft (BimCat.centralUnit z hz) _ :=
  BimCat.hostS_range (BimCat.cutι_range z hz _ hidem hstar)
    (dualCut_range R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR z hz hidem hstar) rfl (carrierHom_iso_of R hV hp P Q pPQ H hG pH hgi) hpZ
    (BimCat.centralUnit_idem z hz hidem)

/-- **The host map is an isometry** when the corner `p F(V ⊗ Vᵛ) p` lies in the range of the
chart (Section 15: `F(Z_R)` is the sum of the `E_(z^R_j)`). -/
theorem hostMap_iso
    (hZ : unitLeft (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter ≫
      unitRight (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter ≫
      BimCat.adj (carrierHom R hV hp hG pH pPQ) ≫ carrierHom R hV hp hG pH pPQ =
      unitLeft (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter ≫
      unitRight (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter) :
    hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR H hG pH z hz hidem hstar ≫
      BimCat.adj (hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
        pQ_PQ snakeL snakeR H hG pH z hz hidem hstar) = 𝟙 _ :=
  BimCat.hostS_iso (BimCat.cutι_iso z hz _ hidem hstar)
    (dualCut_iso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR z hz hidem hstar)
    (BimCat.cutι_range z hz _ hidem hstar)
    (dualCut_range R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR z hz hidem hstar) rfl hZ

variable {μ : Matrix Y'' (Y'' × Y'') ℂ} {u : Matrix Y'' Unit ℂ}
  (hS : SpecialDaggerFrobeniusMatrix μ u 1)
  (hμ : CodeFamily.Carrier.Hom (H.tensor H) H μ)
  (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) H u)

include hcapG hcupG in
/-- The unit square of the host map on the opened coordinates. -/
theorem hostMap_unit_open (c : ℂ) (hU : g * u = c • cupM) :
    ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hu pU pH) ≫
        BimCat.adj (hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP
          pQP_Q pQ_PQ snakeL snakeR H hG pH z hz hidem hstar) =
      c • (BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar).dualCoev := by
  have hΦ : BimCat.adj (carrierTensorIso R P Q hV hp pP pQ pPQ).hom =
      (carrierTensorIso R P Q hV hp pP pQ pPQ).inv := rfl
  have hFu : carrierHom R hV hp hu pU pH ≫ carrierHom R hV hp hG pH pPQ =
      c • carrierHom R hV hp hcup pU pPQ :=
    OpenedCarrierData.openedHom_comp_eq_smul _ _ _ c hU
  have hD := dualCarrierHom_coev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P
    pP_QP pQP_Q pQ_PQ snakeL snakeR hcapG hcupG
  have hDi := dualCarrierHom_iso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P
    pP_QP pQP_Q pQ_PQ snakeL snakeR
  dsimp only [hostMap, BimCat.hostS, BimCat.hostTau, dualCut]
  rw [adj_comp_bim, BimCat.adj_adj_host, adj_comp_bim, hΦ,
    BimCat.adj_tensorHom_bim, adj_comp_bim]
  simp only [Category.assoc]
  rw [reassoc_of% hFu, Linear.smul_comp, Linear.comp_smul]
  congr 1
  have hD' : (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ ≫
      (carrierTensorIso R P Q hV hp pP pQ pPQ).inv =
      (carrierData R P hV hp pP).letter.dualCoev ≫ ((carrierData R P hV hp pP).letter ◁
        dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
          pQ_PQ snakeL snakeR) := hD.symm
  rw [reassoc_of% hD', ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
    reassoc_of% hDi, Chains.BimCat.dualCoev_conj _ (BimCat.cutι_iso z hz _ hidem hstar)]

include hcapG hcupG in
/-- **The host map is unital** (Section 15): if the chart sends the unit of the host to `c`
times the identity of `V` (`g u = c · cup`), the unit of the host goes to the unit `c coev_M` of
`E_p`. -/
theorem hostMap_unit (c : ℂ) (hU : g * u = c • cupM) :
    (letterAlg R H hS hV hp hμ hu pH).unit ≫
        BimCat.adj (hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP
          pQP_Q pQ_PQ snakeL snakeR H hG pH z hz hidem hstar) =
      (BimCat.cutEnd z hz (carrierData R P hV hp pP).letter hidem hstar c).unit := by
  rw [letterUnit_eq R H hS hV hp hμ hu pH pU]
  exact hostMap_unit_open R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
    pQ_PQ snakeL snakeR hcapG hcupG H hG pH z hz hidem hstar hu c hU

end Resolution

end SymPlGH.Evaluation.Odd
