module

public import SymPlGH.Evaluation.Odd.Fine.HostOpened

/-!
# The opened right square of a passage with an action (the proof of Lemma 15.16)

Lemma 15.16.

For carriers `P`, `Y_S`, a natural passage `c : P ⊗ Y_S → Y_S ⊗ P`, a natural right action
`act : Y_S ⊗ P → Y_S` and a natural twist `r : P ⊗ P → P ⊗ P`:

* `tensorOpened_rightSquare`: the matrix right square
  `c (1 ⊗ act) = (act ⊗ 1) a (1 ⊗ r) a^* (c ⊗ 1) a` opens to the right square of the opened passage
  `Φ F(c) Φ⁻¹` with the opened action `Φ F(act)` and the opened twist `Φ F(r) Φ⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r₀ : ℕ} {V : Matrix (Fin k) (Fin r₀) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {X Ys : Type} [Fintype X] [DecidableEq X] [Fintype Ys] [DecidableEq Ys]

/-- **The opened right square** (the proof of Lemma 15.16): the matrix square
`c (1 ⊗ act) = (act ⊗ 1) a_(Y,P,P) (1 ⊗ r) a_(Y,P,P)^* (c ⊗ 1) a_(P,Y,P)` gives
`(1 ⊗ Φ F(act)) Φ F(c) Φ⁻¹ = α⁻¹ (Φ F(c) Φ⁻¹ ⊗ 1) α (1 ⊗ Φ F(r) Φ⁻¹) α⁻¹ (Φ F(act) ⊗ 1)`. -/
theorem tensorOpened_rightSquare {P : F.Carrier X} {Yc : F.Carrier Ys}
    {c : Matrix (Ys × X) (X × Ys) ℂ} {act : Matrix Ys (Ys × X) ℂ} {r : Matrix (X × X) (X × X) ℂ}
    (hc : Carrier.Hom (P.tensor Yc) (Yc.tensor P) c) (hact : Carrier.Hom (Yc.tensor P) Yc act)
    (hr : Carrier.Hom (P.tensor P) (P.tensor P) r) (pP : CPass R V P) (pY : CPass R V Yc)
    (pPY : CPass R V (P.tensor Yc)) (pYP : CPass R V (Yc.tensor P)) (pPP : CPass R V (P.tensor P))
    (pP_YP : CPass R V (P.tensor (Yc.tensor P))) (pPY_P : CPass R V ((P.tensor Yc).tensor P))
    (pY_PP : CPass R V (Yc.tensor (P.tensor P))) (pYP_P : CPass R V ((Yc.tensor P).tensor P))
    (hmat : c * ((1 : Matrix X X ℂ) ⊗ₖ act) =
      (act ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat Ys X X * ((1 : Matrix Ys Ys ℂ) ⊗ₖ r) *
        (Carrier.assocMat Ys X X)ᴴ * (c ⊗ₖ (1 : Matrix X X ℂ)) * Carrier.assocMat X Ys X) :
    (FO R hV hp P pP ◁ ((carrierTensorIso R Yc P hV hp pY pP pYP).hom ≫ carrierHom R hV hp hact pYP pY)) ≫
        tensorOpened R hV hp hc pP pY pPY pY pP pYP =
      (α_ (FO R hV hp P pP) (FO R hV hp Yc pY) (FO R hV hp P pP)).inv ≫
        (tensorOpened R hV hp hc pP pY pPY pY pP pYP ▷ FO R hV hp P pP) ≫
        (α_ (FO R hV hp Yc pY) (FO R hV hp P pP) (FO R hV hp P pP)).hom ≫
        (FO R hV hp Yc pY ◁ tensorOpened R hV hp hr pP pP pPP pP pP pPP) ≫
        (α_ (FO R hV hp Yc pY) (FO R hV hp P pP) (FO R hV hp P pP)).inv ≫
        (((carrierTensorIso R Yc P hV hp pY pP pYP).hom ≫ carrierHom R hV hp hact pYP pY) ▷
          FO R hV hp P pP) := by
  apply (cancel_mono (carrierTensorIso R Yc P hV hp pY pP pYP).hom).mp
  simp only [Category.assoc]
  rw [push_mulLeft P hact pY pP pYP pY pP pYP_P pYP,
    reassoc_of% (push_assocInv Yc P P pY pP pP pYP pPP pYP_P pY_PP),
    reassoc_of% (push_whiskerLeft Yc hr pY pP pP pPP pP pP pPP pY_PP pY_PP),
    reassoc_of% (push_assoc Yc P P pY pP pP pYP pPP pYP_P pY_PP),
    reassoc_of% (push_whiskerRight P hc pP pY pPY pY pP pYP pP pPY_P pYP_P),
    reassoc_of% (push_assocInv P Yc P pP pY pP pPY pYP pPY_P pP_YP)]
  unfold tensorOpened
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% (push_mulRight P hact pP pY pP pYP pY pP_YP pPY)]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  simp only [Matrix.mul_assoc] at hmat ⊢
  exact hmat

end SymPlGH.Evaluation.Odd.Fine
