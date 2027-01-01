module

public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.LetterProduct
public import SymPlGH.Evaluation.Odd.Structure.CornerActRestrict
public import SymPlGH.Evaluation.Odd.Chains.BimHostIso

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opening of an inclusion of hosts (Section 15)

Lemma 13.19 (the opening is strong monoidal and opens the maps natural for the codes),
Lemma 15.16 (the fine host maps into the host of the chart), Lemma 15.16.

For carriers `P`, `Q`, `A` of a code family, a map `K : P ⊗ Q → P ⊗ A` natural for the codes, products `μ₁` of
`P ⊗ Q` and `μ₂` of `P ⊗ A` natural for the codes with `μ₂ (K ⊗ K) = α K μ₁`, and units with `K u₁ = β u₂`, the map
`ι₀ = Φ F(K) : F(P) ⊗ F(Q) → F(P ⊗ A)` (`inclOpen`, `Φ` the tensor comparison) satisfies
`(ι₀ ⊗ ι₀) Φ₂ F(μ₂) = α ((Φ ⊗ Φ) Φ₂ F(μ₁) Φ⁻¹) ι₀` for the opened products (`inclOpen_mul`), carries the opened
unit `U F(u₁) Φ⁻¹` to `β U F(u₂)` (`inclOpen_unit`), and is isometric when `K` is (`inclOpen_iso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y₁ Y₂ Y₃ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₃] [DecidableEq Y₃]
  {P : F.Carrier Y₁} {Q : F.Carrier Y₂} {A : F.Carrier Y₃}
  (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q)) (pPA : CPass R V (P.tensor A))
  {K₀ : Matrix (Y₁ × Y₃) (Y₁ × Y₂) ℂ} (hK : Carrier.Hom (P.tensor Q) (P.tensor A) K₀)

/-- **The opening of an inclusion of hosts**: `Φ F(K) : F(P) ⊗ F(Q) → F(P ⊗ A)`. -/
def inclOpen : FO R hV hp P pP ⊗ FO R hV hp Q pQ ⟶ FO R hV hp (P.tensor A) pPA :=
  (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫ carrierHom R hV hp hK pPQ pPA

/-- **The opening of an inclusion of hosts carries the opened product** (Lemma 13.19): from
`μ₂ (K ⊗ K) = α K μ₁`, `(ι₀ ⊗ ι₀) Φ₂ F(μ₂) = α ((Φ ⊗ Φ) Φ₂ F(μ₁) Φ⁻¹) ι₀`. -/
theorem inclOpen_mul {μ₁ : Matrix (Y₁ × Y₂) ((Y₁ × Y₂) × (Y₁ × Y₂)) ℂ}
    {μ₂ : Matrix (Y₁ × Y₃) ((Y₁ × Y₃) × (Y₁ × Y₃)) ℂ}
    (hμ₁ : Carrier.Hom ((P.tensor Q).tensor (P.tensor Q)) (P.tensor Q) μ₁)
    (hμ₂ : Carrier.Hom ((P.tensor A).tensor (P.tensor A)) (P.tensor A) μ₂)
    (pPQ2 : CPass R V ((P.tensor Q).tensor (P.tensor Q))) (pPA2 : CPass R V ((P.tensor A).tensor (P.tensor A)))
    (α : ℂ) (hKμ : μ₂ * (K₀ ⊗ₖ K₀) = α • (K₀ * μ₁)) :
    (inclOpen R hV hp pP pQ pPQ pPA hK ⊗ₘ inclOpen R hV hp pP pQ pPQ pPA hK) ≫
        (carrierTensorIso R (P.tensor A) (P.tensor A) hV hp pPA pPA pPA2).hom ≫ carrierHom R hV hp hμ₂ pPA2 pPA =
      α • ((((carrierTensorIso R P Q hV hp pP pQ pPQ).hom ⊗ₘ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ≫
        (carrierTensorIso R (P.tensor Q) (P.tensor Q) hV hp pPQ pPQ pPQ2).hom ≫ carrierHom R hV hp hμ₁ pPQ2 pPQ ≫
          (carrierTensorIso R P Q hV hp pP pQ pPQ).inv) ≫ inclOpen R hV hp pP pQ pPQ pPA hK) := by
  have hnat := carrierTensorIso_natural R hV hp hK hK pPQ pPQ pPQ2 pPA pPA pPA2
  have h1 : carrierHom R hV hp (hK.kron hK) pPQ2 pPA2 ≫ carrierHom R hV hp hμ₂ pPA2 pPA =
      α • (carrierHom R hV hp hμ₁ pPQ2 pPQ ≫ carrierHom R hV hp hK pPQ pPA) := by
    rw [carrierHom_comp, carrierHom_comp,
      carrierHom_congr R hV hp ((hK.kron hK).comp hμ₂) ((Carrier.Hom.comp hμ₁ hK).smul α) hKμ pPQ2 pPA,
      carrierHom_smul R hV hp (Carrier.Hom.comp hμ₁ hK) α]
  unfold inclOpen
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← Category.assoc (carrierHom R hV hp hK pPQ pPA ⊗ₘ _),
    ← hnat]
  simp only [Category.assoc]
  rw [h1, Linear.comp_smul, Linear.comp_smul]
  refine congrArg (HSMul.hSMul _) ?_
  simp only [Iso.inv_hom_id_assoc]

/-- **The opening of an inclusion of hosts carries the opened unit**: from `K u₁ = β u₂`,
`U F(u₁) Φ⁻¹ ι₀ = β U F(u₂)`. -/
theorem inclOpen_unit {u₁ : Matrix (Y₁ × Y₂) Unit ℂ} {u₂ : Matrix (Y₁ × Y₃) Unit ℂ}
    (hu₁ : Carrier.Hom (Carrier.unitC F) (P.tensor Q) u₁) (hu₂ : Carrier.Hom (Carrier.unitC F) (P.tensor A) u₂)
    (pE : CPass R V (Carrier.unitC F)) (β : ℂ) (hKu : K₀ * u₁ = β • u₂) :
    ((unitCarrierIso R hV hp pE).hom ≫ carrierHom R hV hp hu₁ pE pPQ ≫
        (carrierTensorIso R P Q hV hp pP pQ pPQ).inv) ≫ inclOpen R hV hp pP pQ pPQ pPA hK =
      β • ((unitCarrierIso R hV hp pE).hom ≫ carrierHom R hV hp hu₂ pE pPA) := by
  unfold inclOpen
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [carrierHom_comp, carrierHom_congr R hV hp (hu₁.comp hK) (hu₂.smul β) hKu pE pPA,
    carrierHom_smul R hV hp hu₂ β, Linear.comp_smul]

/-- **The opening of an isometric inclusion of hosts is an isometry.** -/
theorem inclOpen_iso (hKi : K₀ᴴ * K₀ = 1) :
    inclOpen R hV hp pP pQ pPQ pPA hK ≫ BimCat.adj (inclOpen R hV hp pP pQ pPQ pPA hK) = 𝟙 _ := by
  have ha := adj_carrierHom R hV hp hK pPQ pPA
  unfold inclOpen
  rw [BimCat.adj_comp_bim', Category.assoc, ← Category.assoc (carrierHom R hV hp hK pPQ pPA)]
  change _ ≫ (carrierHom R hV hp hK pPQ pPA ≫
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (carrierHom R hV hp hK pPQ pPA)) ≫ _ = _
  rw [ha, carrierHom_comp, carrierHom_congr R hV hp (hK.comp hK.adjoint) (Carrier.Hom.id _) hKi pPQ pPQ,
    carrierHom_id, Category.id_comp]
  have hΦ : BimCat.adj (carrierTensorIso R P Q hV hp pP pQ pPQ).hom = (carrierTensorIso R P Q hV hp pP pQ pPQ).inv := by
    apply BimCat.mat_injective
    rw [BimCat.mat_adj]
    rfl
  rw [hΦ, Iso.hom_inv_id]

end SymPlGH.Evaluation.Odd.Fine
