module

public import SymPlGH.Evaluation.Odd.Structure.OuterWireLaws
public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opened wire is an imprimitivity bimodule (Lemma 13.19 and Section 15)

Lemma 15.16 (`M := pW` is an invertible A-N bimodule, and `W ⊗_N -` is
an autoequivalence of left N-modules; `W = F(V)`, and by Lemma 13.19: `F(V)ᵛ ≅ F(Vᵛ)`).

For a carrier `P` on the coordinates `Y` with the pointwise products `ρ : P ⊗ A → P`, `ν : A ⊗ P → P`
(the matrix `copy^*`) of a carrier `A` on both sides, and a dual carrier `Q` with the cap and cup of the
coordinates, the opened wire `W = F(P)` carries the two `N`-valued inner products of `N = F(A)`:

* the right inner product `⟨ξ, w⟩_N = λ_N (ev_W ⊗ 1) a^* (1 ⊗ r_W^*)` (the adjoint curry of the right
  action against the genuine evaluation), which opens to the pointwise product `Vᵛ ⊗ V → A`
  (`wire_rInner_open`);
* the left inner product `_N⟨x, ξ⟩`, the adjoint of the curry `ρ⁻¹ (1 ⊗ coev_W) a⁻¹ (λ_W ⊗ 1)` of the left
  action against the genuine coevaluation, which opens to the pointwise product `V ⊗ Vᵛ → A`
  (`wire_lCurry_open`).

`wire_imprimitivity`: **`x ⟨ξ, w⟩_N = _N⟨x, ξ⟩ w`**, both sides being the opening of the pointwise product
of three functions on the coordinates (associativity of the pointwise product). The unitary dual map
`F(P)ᵛ ≅ F(Q)` of Lemma 13.19 (`dualCarrierHom_ev`, `dualCarrierHom_coev`) carries the genuine evaluation
and coevaluation to the opened cap and cup.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Matrices

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The opened right inner product on the coordinates is the pointwise product**:
`λ (cap ⊗ 1) a (1 ⊗ copy) = copy^*`. -/
theorem copy_rInner_mat :
    Carrier.leftUnitorMat Y * ((Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        Carrier.assocMat Y Y Y * ((1 : Matrix Y Y ℂ) ⊗ₖ (coordinateCopy (C := Y))ᴴᴴ) =
      (coordinateCopy (C := Y))ᴴ := by
  rw [conjTranspose_conjTranspose, wireCopyAdj_eq, wireCopy_eq]
  ext x ⟨u, v⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Carrier.onesRow,
    Carrier.leftUnitorMat, Carrier.assocMat, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm, ite_and]
  by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp_all [eq_comm]

/-- **The opened left curry on the coordinates is the copy**: `(copy^* ⊗ 1) a (1 ⊗ cup) ρ⁻¹ = copy`. -/
theorem copy_lCurry_mat :
    ((coordinateCopy (C := Y))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat Y Y Y *
        ((1 : Matrix Y Y ℂ) ⊗ₖ (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ)) *
        (Carrier.rightUnitorMat Y)ᴴ = coordinateCopy (C := Y) := by
  rw [wireCopyAdj_eq, wireCopy_eq, wireRU_adj_eq]
  ext ⟨u, v⟩ x
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Carrier.onesRow,
    Carrier.assocMat, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm, ite_and]
  by_cases h1 : u = x <;> by_cases h2 : v = x <;> simp_all [eq_comm]

/-- **The pointwise product is associative across the two inner products**:
`copy^* (1 ⊗ copy^*) a^* = copy^* (copy^* ⊗ 1)`. -/
theorem copy_imprimitivity_mat :
    (coordinateCopy (C := Y))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ (coordinateCopy (C := Y))ᴴ) *
        (Carrier.assocMat Y Y Y)ᴴ =
      (coordinateCopy (C := Y))ᴴ * ((coordinateCopy (C := Y))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [copyAdj_rightAssoc, Matrix.mul_assoc _ (Carrier.assocMat Y Y Y), assocMat_mul_conjTranspose,
    Matrix.mul_one]

end Matrices

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P Q A : F.Carrier Y)
  (hρ : Carrier.Hom (P.tensor A) P (coordinateCopy (C := Y))ᴴ)
  (hν : Carrier.Hom (A.tensor P) P (coordinateCopy (C := Y))ᴴ)
  (hcap : Carrier.Hom (Q.tensor P) (Carrier.unitC F) (Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ))
  (hcup : Carrier.Hom (Carrier.unitC F) (P.tensor Q) (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ))

include hρ hcap in
/-- **The opened right inner product as a natural map** `Q ⊗ P → A`: `λ (cap ⊗ 1) a (1 ⊗ ρ^*)`. -/
theorem hom_rInner :
    Carrier.Hom (Q.tensor P) A
      (Carrier.leftUnitorMat Y * ((Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        Carrier.assocMat Y Y Y * ((1 : Matrix Y Y ℂ) ⊗ₖ (coordinateCopy (C := Y))ᴴᴴ)) := by
  have h := (((Carrier.Hom.id Q).kron hρ.adjoint).comp (Carrier.Hom.assoc Q P A)).comp
    ((hcap.kron (Carrier.Hom.id A)).comp (Carrier.hom_unitor A))
  simpa only [Matrix.mul_assoc] using h

include hν hcup in
/-- **The opened left curry as a natural map** `A → P ⊗ Q`: `(ν ⊗ 1) a (1 ⊗ cup) ρ⁻¹`. -/
theorem hom_lCurry :
    Carrier.Hom A (P.tensor Q)
      (((coordinateCopy (C := Y))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat Y Y Y *
        ((1 : Matrix Y Y ℂ) ⊗ₖ (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ)) *
        (Carrier.rightUnitorMat Y)ᴴ) := by
  have h := (((Carrier.hom_rightUnitor A).adjoint.comp ((Carrier.Hom.id A).kron hcup)).comp
    (Carrier.Hom.assoc A P Q)).comp (hν.kron (Carrier.Hom.id Q))
  simpa only [Matrix.mul_assoc] using h

include hρ hcap in
/-- The pointwise product `Q ⊗ P → A` is natural. -/
theorem hom_copyQP : Carrier.Hom (Q.tensor P) A (coordinateCopy (C := Y))ᴴ := by
  have h := hom_rInner P Q A hρ hcap
  rwa [copy_rInner_mat] at h

include hν hcup in
/-- The copy `A → P ⊗ Q` is natural. -/
theorem hom_copyAPQ : Carrier.Hom A (P.tensor Q) (coordinateCopy (C := Y)) := by
  have h := hom_lCurry P Q A hν hcup
  rwa [copy_lCurry_mat] at h

variable (pP : CPass R V P) (pQ : CPass R V Q) (pA : CPass R V A) (pU : CPass R V (Carrier.unitC F))
  (pPA : CPass R V (P.tensor A)) (pAP : CPass R V (A.tensor P)) (pPQ : CPass R V (P.tensor Q))
  (pQP : CPass R V (Q.tensor P))

/-- `(X ◁ Φ_(P,A)⁻¹) a⁻¹ (Φ_(X,P) ▷ A) = Φ_(X,P⊗A) F(a) Φ_(X⊗P,A)⁻¹`: the opened associator. -/
theorem assoc_open_inv {Z : Type} [Fintype Z] [DecidableEq Z] (X : F.Carrier Z) (B C : F.Carrier Y)
    (pX : CPass R V X) (pB : CPass R V B) (pC : CPass R V C) (pXB : CPass R V (X.tensor B))
    (pBC : CPass R V (B.tensor C)) (pXB_C : CPass R V ((X.tensor B).tensor C))
    (pX_BC : CPass R V (X.tensor (B.tensor C))) :
    (FO R hV hp X pX ◁ (carrierTensorIso R B C hV hp pB pC pBC).inv) ≫ (α_ _ _ _).inv ≫
        ((carrierTensorIso R X B hV hp pX pB pXB).hom ▷ FO R hV hp C pC) =
      (carrierTensorIso R X (B.tensor C) hV hp pX pBC pX_BC).hom ≫
        carrierHom R hV hp (Carrier.Hom.assoc X B C) pX_BC pXB_C ≫
        (carrierTensorIso R (X.tensor B) C hV hp pXB pC pXB_C).inv := by
  have as := carrierTensorIso_assoc' R hV hp X B C pX pB pC pXB pBC pXB_C pX_BC
  have as2 : (carrierTensorIso R X (B.tensor C) hV hp pX pBC pX_BC).hom ≫
      carrierHom R hV hp (Carrier.Hom.assoc X B C) pX_BC pXB_C =
      (FO R hV hp X pX ◁ (carrierTensorIso R B C hV hp pB pC pBC).inv) ≫ (α_ _ _ _).inv ≫
        ((carrierTensorIso R X B hV hp pX pB pXB).hom ▷ FO R hV hp C pC) ≫
        (carrierTensorIso R (X.tensor B) C hV hp pXB pC pXB_C).hom := by
    rw [← as]
    simp only [Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% as2, Iso.hom_inv_id, Category.comp_id]

variable (pQ_PA : CPass R V (Q.tensor (P.tensor A))) (pQP_A : CPass R V ((Q.tensor P).tensor A))
  (pUA : CPass R V ((Carrier.unitC F).tensor A))

include pQ_PA pQP_A pUA in
/-- **The opened right inner product** (before the dual map): through the comparison of `F(Q) ⊗ F(P)`
it is the opening of the pointwise product `Q ⊗ P → A`. -/
theorem rInner_carrierEv :
    (FO R hV hp Q pQ ◁ BimCat.adj ((carrierTensorIso R P A hV hp pP pA pPA).hom ≫
        carrierHom R hV hp hρ pPA pP)) ≫ (α_ _ _ _).inv ≫
      (carrierEv R hV hp P Q hcap pP pQ pU pQP ▷ FO R hV hp A pA) ≫ (λ_ (FO R hV hp A pA)).hom =
    (carrierTensorIso R Q P hV hp pQ pP pQP).hom ≫ carrierHom R hV hp (hom_copyQP P Q A hρ hcap) pQP pA := by
  have hadj : BimCat.adj ((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP) =
      carrierHom R hV hp hρ.adjoint pP pPA ≫ (carrierTensorIso R P A hV hp pP pA pPA).inv := by
    rw [Chains.BimCat.adj_comp']
    exact congrArg₂ (· ≫ ·) (adj_carrierHom R hV hp hρ pPA pP) rfl
  have hA := assoc_open_inv R hV hp Q P A pQ pP pA pQP pPA pQP_A pQ_PA
  have nr := nat_right Q hρ.adjoint pQ pP pPA pQP pQ_PA (hV := hV) (hp := hp)
  have nl := nat_left A hcap pQP pU pA pQP_A pUA (hV := hV) (hp := hp)
  have lu := carrierTensorIso_leftUnit R hV hp A pU pA pUA
  have hU : ((unitCarrierIso R hV hp pU).inv ▷ FO R hV hp A pA) ≫ (λ_ (FO R hV hp A pA)).hom =
      (carrierTensorIso R (Carrier.unitC F) A hV hp pU pA pUA).hom ≫
        carrierHom R hV hp (Carrier.hom_unitor A) pUA pA := by
    rw [← lu, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  have hN : (carrierTensorIso R (Q.tensor P) A hV hp pQP pA pQP_A).inv ≫
      (carrierHom R hV hp hcap pQP pU ▷ FO R hV hp A pA) =
      carrierHom R hV hp (hcap.kron (Carrier.Hom.id A)) pQP_A pUA ≫
        (carrierTensorIso R (Carrier.unitC F) A hV hp pU pA pUA).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% nl, Iso.hom_inv_id, Category.comp_id]
  unfold carrierEv
  rw [hadj]
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hA, reassoc_of% hN, hU, Iso.inv_hom_id_assoc, reassoc_of% nr, carrierHom_comp,
    carrierHom_comp, carrierHom_comp]
  congr 1
  apply carrierHom_congr
  refine Eq.trans ?_ copy_rInner_mat
  simp only [Matrix.mul_assoc]

variable (pAU : CPass R V (A.tensor (Carrier.unitC F))) (pA_PQ : CPass R V (A.tensor (P.tensor Q)))
  (pAP_Q : CPass R V ((A.tensor P).tensor Q))

include pAU pA_PQ pAP_Q in
/-- **The opened left curry** (before the dual map): the curry of the left action against the opened cup is
the opening of the copy `A → P ⊗ Q` read through the comparison. -/
theorem lCurry_carrierCoev :
    (ρ_ (FO R hV hp A pA)).inv ≫ (FO R hV hp A pA ◁ carrierCoev R hV hp P Q hcup pP pQ pU pPQ) ≫
        (α_ _ _ _).inv ≫
        (((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP) ▷ FO R hV hp Q pQ) =
      carrierHom R hV hp (hom_copyAPQ P Q A hν hcup) pA pPQ ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).inv := by
  have ru := carrierTensorIso_rightUnit' R hV hp A pU pA pAU
  have hR : (ρ_ (FO R hV hp A pA)).inv ≫ (FO R hV hp A pA ◁ (unitCarrierIso R hV hp pU).hom) =
      carrierHom R hV hp (Carrier.hom_rightUnitor A).adjoint pA pAU ≫
        (carrierTensorIso R A (Carrier.unitC F) hV hp pA pU pAU).inv := by
    rw [← ru]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have nr := nat_right A hcup pA pU pPQ pAU pA_PQ (hV := hV) (hp := hp)
  have hC : (carrierTensorIso R A (Carrier.unitC F) hV hp pA pU pAU).inv ≫
      (FO R hV hp A pA ◁ carrierHom R hV hp hcup pU pPQ) =
      carrierHom R hV hp ((Carrier.Hom.id A).kron hcup) pAU pA_PQ ≫
        (carrierTensorIso R A (P.tensor Q) hV hp pA pPQ pA_PQ).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% nr, Iso.hom_inv_id, Category.comp_id]
  have hA := assoc_open_inv R hV hp A P Q pA pP pQ pAP pPQ pAP_Q pA_PQ
  have nl := nat_left Q hν pAP pP pQ pAP_Q pPQ (hV := hV) (hp := hp)
  have hN : (carrierTensorIso R (A.tensor P) Q hV hp pAP pQ pAP_Q).inv ≫
      (carrierHom R hV hp hν pAP pP ▷ FO R hV hp Q pQ) =
      carrierHom R hV hp (hν.kron (Carrier.Hom.id Q)) pAP_Q pPQ ≫
        (carrierTensorIso R P Q hV hp pP pQ pPQ).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% nl, Iso.hom_inv_id, Category.comp_id]
  unfold carrierCoev
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hR, reassoc_of% hC, reassoc_of% hA, Iso.inv_hom_id_assoc, hN,
    carrierHom_comp_assoc, carrierHom_comp_assoc, carrierHom_comp_assoc]
  congr 1
  apply carrierHom_congr
  refine Eq.trans ?_ copy_lCurry_mat
  simp only [Matrix.mul_assoc]

variable (pP_QP : CPass R V (P.tensor (Q.tensor P))) (pPQ_P : CPass R V ((P.tensor Q).tensor P))

include pP_QP pPQ_P in
/-- **The opened imprimitivity identity** (associativity of the pointwise product of three functions):
`x (ξ w) = (x ξ) w` for the opened pointwise products of `F(P)`, `F(Q)`, `F(P)` into `F(A)` and `F(P)`. -/
theorem copy_assoc_open :
    (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp P pP)).hom ≫
        (FO R hV hp P pP ◁ ((carrierTensorIso R Q P hV hp pQ pP pQP).hom ≫
          carrierHom R hV hp (hom_copyQP P Q A hρ hcap) pQP pA)) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP =
      (((carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫
          carrierHom R hV hp (hom_copyAPQ P Q A hν hcup).adjoint pPQ pA) ▷ FO R hV hp P pP) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP := by
  have nr := nat_right P (hom_copyQP P Q A hρ hcap) pP pQP pA pP_QP pPA (hV := hV) (hp := hp)
  have as := carrierTensorIso_assoc R hV hp P Q P pP pQ pP pPQ pQP pPQ_P pP_QP
  have nl := nat_left P (hom_copyAPQ P Q A hν hcup).adjoint pPQ pA pP pPQ_P pAP (hV := hV) (hp := hp)
  simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [reassoc_of% nr, ← reassoc_of% as, reassoc_of% nl, carrierHom_comp, carrierHom_comp, carrierHom_comp]
  congr 2
  apply carrierHom_congr
  have h := copy_imprimitivity_mat (Y := Y)
  simpa only [Matrix.mul_assoc] using h

include hν hcup hcap pQP pQ pPQ pU pQ_PA pQP_A pUA pAU pA_PQ pAP_Q pP_QP pPQ_P in
/-- **The imprimitivity identity through a unitary dual map**: if `D : Wᵛ → F(Q)` carries the genuine
evaluation and coevaluation of `W = F(P)` to the opened cap and cup, then `x ⟨ξ, w⟩_N = _N⟨x, ξ⟩ w`. -/
theorem wire_imprimitivity_of_dual (D : BimCat.dualObj (FO R hV hp P pP) ⟶ FO R hV hp Q pQ)
    (hev : (D ▷ FO R hV hp P pP) ≫ carrierEv R hV hp P Q hcap pP pQ pU pQP = (FO R hV hp P pP).dualEv)
    (hcoev : (FO R hV hp P pP).dualCoev ≫ (FO R hV hp P pP ◁ D) = carrierCoev R hV hp P Q hcup pP pQ pU pPQ)
    (hDi : D ≫ BimCat.adj D = 𝟙 _) :
    (α_ (FO R hV hp P pP) (BimCat.dualObj (FO R hV hp P pP)) (FO R hV hp P pP)).hom ≫
        (FO R hV hp P pP ◁ ((BimCat.dualObj (FO R hV hp P pP) ◁
          BimCat.adj ((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP)) ≫
          (α_ _ _ _).inv ≫ ((FO R hV hp P pP).dualEv ▷ FO R hV hp A pA) ≫ (λ_ (FO R hV hp A pA)).hom)) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP =
      (BimCat.adj ((ρ_ (FO R hV hp A pA)).inv ≫ (FO R hV hp A pA ◁ (FO R hV hp P pP).dualCoev) ≫
          (α_ _ _ _).inv ≫ (((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP) ▷
            BimCat.dualObj (FO R hV hp P pP))) ▷ FO R hV hp P pP) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP := by
  have e1 : (BimCat.dualObj (FO R hV hp P pP) ◁
      BimCat.adj ((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP)) ≫
      (α_ _ _ _).inv ≫ ((FO R hV hp P pP).dualEv ▷ FO R hV hp A pA) ≫ (λ_ (FO R hV hp A pA)).hom =
      (D ▷ FO R hV hp P pP) ≫ (carrierTensorIso R Q P hV hp pQ pP pQP).hom ≫
        carrierHom R hV hp (hom_copyQP P Q A hρ hcap) pQP pA := by
    rw [← hev]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.associator_inv_naturality_left_assoc]
    rw [reassoc_of% (MonoidalCategory.whisker_exchange (Y := FO R hV hp P pP)
      (Z := FO R hV hp P pP ⊗ FO R hV hp A pA) D
      (BimCat.adj ((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP)))]
    rw [rInner_carrierEv R hV hp P Q A hρ hcap pP pQ pA pU pPA pQP pQ_PA pQP_A pUA]
  have e2 : (FO R hV hp P pP).dualCoev =
      carrierCoev R hV hp P Q hcup pP pQ pU pPQ ≫ (FO R hV hp P pP ◁ BimCat.adj D) := by
    rw [← hcoev, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hDi, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have e3 : (ρ_ (FO R hV hp A pA)).inv ≫ (FO R hV hp A pA ◁ (FO R hV hp P pP).dualCoev) ≫
      (α_ _ _ _).inv ≫ (((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP) ▷
        BimCat.dualObj (FO R hV hp P pP)) =
      carrierHom R hV hp (hom_copyAPQ P Q A hν hcup) pA pPQ ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
        (FO R hV hp P pP ◁ BimCat.adj D) := by
    rw [e2, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange,
      reassoc_of% (lCurry_carrierCoev R hV hp P Q A hν hcup pP pQ pA pU pAP pPQ pAU pA_PQ pAP_Q)]
  have hΦ : BimCat.adj (carrierTensorIso R P Q hV hp pP pQ pPQ).inv =
      (carrierTensorIso R P Q hV hp pP pQ pPQ).hom := Chains.BimCat.adj_adj_bim _
  have hF : BimCat.adj (carrierHom R hV hp (hom_copyAPQ P Q A hν hcup) pA pPQ) =
      carrierHom R hV hp (hom_copyAPQ P Q A hν hcup).adjoint pPQ pA :=
    adj_carrierHom R hV hp (hom_copyAPQ P Q A hν hcup) pA pPQ
  have e4 : BimCat.adj ((ρ_ (FO R hV hp A pA)).inv ≫ (FO R hV hp A pA ◁ (FO R hV hp P pP).dualCoev) ≫
      (α_ _ _ _).inv ≫ (((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP) ▷
        BimCat.dualObj (FO R hV hp P pP))) =
      (FO R hV hp P pP ◁ D) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫
        carrierHom R hV hp (hom_copyAPQ P Q A hν hcup).adjoint pPQ pA := by
    rw [e3, Chains.BimCat.adj_comp', Chains.BimCat.adj_comp', Chains.BimCat.adj_whiskerLeft_bim,
      Chains.BimCat.adj_adj_bim, hΦ, hF, Category.assoc]
  rw [e1, e4, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [← MonoidalCategory.associator_naturality_middle_assoc]
  rw [copy_assoc_open R hV hp P Q A hρ hν hcap hcup pP pQ pA pPA pAP pPQ pQP pP_QP pPQ_P]

variable (pUP : CPass R V ((Carrier.unitC F).tensor P)) (pPU : CPass R V (P.tensor (Carrier.unitC F)))
  (pUQ : CPass R V ((Carrier.unitC F).tensor Q)) (pQU : CPass R V (Q.tensor (Carrier.unitC F)))
  (pQP_Q : CPass R V ((Q.tensor P).tensor Q)) (pQ_PQ : CPass R V (Q.tensor (P.tensor Q)))
  (hcapG : (Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ) * (Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ)ᴴ =
    (Fintype.card Y : ℂ) • 1)
  (hcupG : (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ)ᴴ * (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ) =
    (Fintype.card Y : ℂ) • 1)

include hν hcup hcap pQP pQ pPQ pU pQ_PA pQP_A pUA pAU pA_PQ pAP_Q pUP pPU pUQ pQU pQP_Q pQ_PQ pP_QP pPQ_P hcapG
  hcupG in
/-- **The opened wire is an imprimitivity bimodule** (Section 15): for `x, w ∈ W = F(P)` and
`ξ ∈ Wᵛ`, `x ⟨ξ, w⟩_N = _N⟨x, ξ⟩ w`, with the right inner product `⟨ξ, w⟩_N` the adjoint curry of the right
action against the genuine evaluation, and the left inner product `_N⟨x, ξ⟩` the adjoint of the curry of the
left action against the genuine coevaluation. Both open to the pointwise product of three functions, through
the unitary dual map `F(P)ᵛ ≅ F(Q)` (Lemma 13.19). -/
theorem wire_imprimitivity :
    (α_ (FO R hV hp P pP) (BimCat.dualObj (FO R hV hp P pP)) (FO R hV hp P pP)).hom ≫
        (FO R hV hp P pP ◁ ((BimCat.dualObj (FO R hV hp P pP) ◁
          BimCat.adj ((carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP)) ≫
          (α_ _ _ _).inv ≫ ((FO R hV hp P pP).dualEv ▷ FO R hV hp A pA) ≫ (λ_ (FO R hV hp A pA)).hom)) ≫
        (carrierTensorIso R P A hV hp pP pA pPA).hom ≫ carrierHom R hV hp hρ pPA pP =
      (BimCat.adj ((ρ_ (FO R hV hp A pA)).inv ≫ (FO R hV hp A pA ◁ (FO R hV hp P pP).dualCoev) ≫
          (α_ _ _ _).inv ≫ (((carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP) ▷
            BimCat.dualObj (FO R hV hp P pP))) ▷ FO R hV hp P pP) ≫
        (carrierTensorIso R A P hV hp pA pP pAP).hom ≫ carrierHom R hV hp hν pAP pP :=
  wire_imprimitivity_of_dual R hV hp P Q A hρ hν hcap hcup pP pQ pA pU pPA pAP pPQ pQP pQ_PA pQP_A pUA pAU
    pA_PQ pAP_Q pP_QP pPQ_P
    (dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      copy_snake_left copy_snake_right)
    (dualCarrierHom_ev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      copy_snake_left copy_snake_right hcapG hcupG)
    (dualCarrierHom_coev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      copy_snake_left copy_snake_right hcapG hcupG)
    (dualCarrierHom_iso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      copy_snake_left copy_snake_right)

end Resolution

end SymPlGH.Evaluation.Odd.Fine
