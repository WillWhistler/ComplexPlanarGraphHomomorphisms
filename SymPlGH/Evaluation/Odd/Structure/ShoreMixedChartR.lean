module

public import SymPlGH.Evaluation.Odd.Structure.ShoreMixedChart
public import SymPlGH.Evaluation.Odd.Structure.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# A chart of one shore read in the S-host of another, on the wire of the first (Section 15)

Lemma 15.16 (the source identification `u = q^(-1/2) F(H) : W' → W` of the
mirror wire), Lemma 15.16.

When the shore `σ` reads its cut wire on the wire of `τ` along a unitary natural `u : W_σ → W_τ` (the mirror shore read
on `W` along the source identification), the chart of `τ` in `W_τ Wᵛ_τ` is read on the pad `ι_σ u` of `σ`:

* `BimCat.pad_conj_swap`: `(a ⊗ ā)((b u)^* ⊗ (b u)‾^*) = ((a u^*) ⊗ (a u^*)‾)(b^* ⊗ b̄^*)`;
* `ShoreSide.mixed_chart_host_pad`: **read in the host of `σ`, the chart of `τ` on a corner, cut by the pad `ι_σ u`, is
  the slice `u ⊗ A_σ` after the opening of `θ`**;
* `ShoreSide.mixed_chart_factor_pad`: that chart lies in the range of the pad.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A pad followed by a unitary, conjugated on the duals.** -/
theorem pad_conj_swap {X W W' Y : BimCat F} (a : X ⟶ W) (b : Y ⟶ W') (u : W' ⟶ W) :
    (a ⊗ₘ conjHom a) ≫ (adj (b ≫ u) ⊗ₘ adj (conjHom (b ≫ u))) =
      ((a ≫ adj u) ⊗ₘ conjHom (a ≫ adj u)) ≫ (adj b ⊗ₘ adj (conjHom b)) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, adj_comp_bim', conjHom_comp, adj_comp_bim',
    conjHom_comp, adj_conjHom u, Category.assoc, Category.assoc]

end Chains.BimCat

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ τ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i i' : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)
  (pD' : CPass O.res V τ.D) (pA' : CPass O.res V τ.A) (pW' : CPass O.res V τ.W) (pWv' : CPass O.res V τ.Wv)
  {f : Matrix (Fin q) (Fin q) ℂ} (hf : Carrier.Hom τ.W σ.W f) (hf' : Carrier.Hom τ.Wv σ.Wv (f.map star))
  {B : BimCat (cornerRefFrobenius hV)}
  (x : B ⟶ (carrierData O.res (τ.D.tensor τ.A) hV hp (passesCarrier_tensor O.res hV hp _ _ pD' pA')).letter)

open scoped Notation.ισ_ιτ_etc Notation.pUc

variable {fu : Matrix (Fin q) (Fin q) ℂ} (hu : Carrier.Hom σ.W τ.W fu)
  (hu' : Carrier.Hom τ.Wv σ.Wv (fuᴴ.map star))

set_option hygiene false in
local notation "uσ" => carrierHom O.res hV hp hu pW pW'

include hu' in
/-- **The chart of `τ` on a corner, read on the pad `ι_σ u` of `σ` and in the host of `σ`, is the slice `u ⊗ A_σ`
after the opening of `θ`** (Lemma 15.16). -/
theorem mixed_chart_host_pad {E : BimCat (cornerRefFrobenius hV)} {e : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _}
    (j : E ⟶ FO O.res hV hp τ.D pD') (hji : j ≫ BimCat.adj j = 𝟙 E)
    (hjr : BimCat.adj j ≫ j = unitLeft e (FO O.res hV hp τ.D pD')) (hjc : UnitCommutes e (FO O.res hV hp τ.D pD'))
    (hpσ : σ.posUnit O hV i ≫ e = e) (hpτ : τ.posUnit O hV i' ≫ e = e) (hfu : fu * fuᴴ = 1) (hfc : fuᴴ * fu = 1)
    {θ : Matrix (Fin q) τ.S ℂ} (hθ : Carrier.Hom τ.D σ.A θ)
    (hmat : (σ.gᴴ * ((fuᴴ ⊗ₖ fuᴴ.map star) * τ.g)) *
        (((1 : Matrix τ.S τ.S ℂ) ⊗ₖ onesCol (Fin q)) * (Carrier.rightUnitorMat τ.S)ᴴ) =
      ((onesCol σ.S ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (Carrier.leftUnitorMat (Fin q))ᴴ) * θ) (c : ℂ) :
    (((c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA')) ≫
        BimCat.adj (τ.shoreHostMap O hV hp i' pD' pA' pW' pWv') ≫ ((ιτ) ⊗ₘ BimCat.conjHom (ιτ))) ≫
        (BimCat.adj ((ισ) ≫ (uσ)) ⊗ₘ BimCat.adj (BimCat.conjHom ((ισ) ≫ (uσ))))) ≫
        σ.shoreHostMap O hV hp i pD pA pW pWv =
      (c • (j ≫ carrierHom O.res hV hp hθ pD' pA)) ≫ (λ_ _).inv ≫
        (openedUnitOf (pUc) σ.D (hom_onesCol σ.D σ.D_rowUnit) pD ▷ _) ≫ σ.hostZeta O hV hp pD pA := by
  have ha : BimCat.adj (uσ) = carrierHom O.res hV hp hu.adjoint pW' pW := adj_carrierHom O.res hV hp hu pW pW'
  have hsw := BimCat.pad_conj_swap (ιτ) (ισ) (uσ)
  rw [ha] at hsw
  have h := mixed_chart_host σ τ O hV hp i i' pD pA pW pWv pD' pA' pW' pWv' hu.adjoint hu' j hji hjr hjc hpσ hpτ
    (by rw [conjTranspose_conjTranspose]; exact hfu) (by rw [conjTranspose_conjTranspose]; exact hfc) hθ hmat c
  simp only [Category.assoc] at h hsw ⊢
  rw [reassoc_of% hsw]
  exact h

include hu' in
/-- **The chart of `τ` on a corner lies in the range of the pad `ι_σ u` of `σ`.** -/
theorem mixed_chart_factor_pad {E : BimCat (cornerRefFrobenius hV)} {e : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _}
    (j : E ⟶ FO O.res hV hp τ.D pD') (hji : j ≫ BimCat.adj j = 𝟙 E)
    (hjr : BimCat.adj j ≫ j = unitLeft e (FO O.res hV hp τ.D pD')) (hjc : UnitCommutes e (FO O.res hV hp τ.D pD'))
    (hpσ : σ.posUnit O hV i ≫ e = e) (hfu : fu * fuᴴ = 1) (c : ℂ) :
    (((c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA')) ≫
        BimCat.adj (τ.shoreHostMap O hV hp i' pD' pA' pW' pWv') ≫ ((ιτ) ⊗ₘ BimCat.conjHom (ιτ))) ≫
        (BimCat.adj ((ισ) ≫ (uσ)) ⊗ₘ BimCat.adj (BimCat.conjHom ((ισ) ≫ (uσ))))) ≫
        (((ισ) ≫ (uσ)) ⊗ₘ BimCat.conjHom ((ισ) ≫ (uσ))) =
      (c • (j ≫ (ρ_ _).inv ≫ (_ ◁ τ.unitAR O hV hp pA') ≫ τ.hostZeta O hV hp pD' pA')) ≫
        BimCat.adj (τ.shoreHostMap O hV hp i' pD' pA' pW' pWv') ≫ ((ιτ) ⊗ₘ BimCat.conjHom (ιτ)) := by
  have ha : BimCat.adj (uσ) = carrierHom O.res hV hp hu.adjoint pW' pW := adj_carrierHom O.res hV hp hu pW pW'
  have hco : BimCat.adj (uσ) ≫ (uσ) = 𝟙 _ := by
    rw [ha, carrierHom_comp, carrierHom_congr O.res hV hp _ (Carrier.Hom.id τ.W) hfu, carrierHom_id]
  have hsw := BimCat.pad_conj_swap (ιτ) (ισ) (uσ)
  rw [ha] at hsw
  have hf := mixed_chart_factor σ τ O hV hp i i' pW pD' pA' pW' pWv' hu.adjoint hu' j hji hjr hjc hpσ c
  have hpad : ((ισ) ≫ (uσ)) ⊗ₘ BimCat.conjHom ((ισ) ≫ (uσ)) =
      ((ισ) ⊗ₘ BimCat.conjHom (ισ)) ≫ ((uσ) ⊗ₘ BimCat.conjHom (uσ)) := by
    rw [BimCat.conjHom_comp, MonoidalCategory.tensorHom_comp_tensorHom]
  have hback : (((ιτ) ≫ carrierHom O.res hV hp hu.adjoint pW' pW) ⊗ₘ
      BimCat.conjHom ((ιτ) ≫ carrierHom O.res hV hp hu.adjoint pW' pW)) ≫ ((uσ) ⊗ₘ BimCat.conjHom (uσ)) =
      (ιτ) ⊗ₘ BimCat.conjHom (ιτ) := by
    rw [← ha, MonoidalCategory.tensorHom_comp_tensorHom, ← BimCat.conjHom_comp, Category.assoc, hco,
      Category.comp_id]
  simp only [Category.assoc] at hf hsw ⊢
  rw [hpad, reassoc_of% hsw, reassoc_of% hf, hback]

end ShoreSide

end SymPlGH.Evaluation.Odd
