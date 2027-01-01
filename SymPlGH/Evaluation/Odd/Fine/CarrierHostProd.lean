module

public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly

/-!
# The opened product of a twisted pair of carriers (Lemma 15.16)

Lemma 15.16 (the product of `Z_R` in the chart is `(μ_(D_L) ⊗ μ_(A_R))(I ⊗ T^* ⊗ I)`),
Lemma 15.16 (the fine host `D_R ⊗ D_L` with the product through the mixed exchange).

* `carrierMul_eq_hostProd`: **the opened product of `P ⊗ Q` given by a matrix `(μ_P ⊗ μ_Q)(I ⊗ u ⊗ I)` is the
  product `(μ ⊗ μ)(I ⊗ F(u) ⊗ I)` of the openings, read through the tensor comparison `φ`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

universe u v

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r₀ : ℕ} {V : Matrix (Fin k) (Fin r₀) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

variable {R hV hp}

variable {P : F.Carrier X} {Q : F.Carrier Y} {μD : Matrix X (X × X) ℂ} {μA : Matrix Y (Y × Y) ℂ}
  {uD : Matrix X Unit ℂ} {uA : Matrix Y Unit ℂ} {r : Matrix (X × X) (X × X) ℂ}
  {s : Matrix (Y × X) (X × Y) ℂ} {u : Matrix (X × Y) (Y × X) ℂ}
  (hμD : Carrier.Hom (P.tensor P) P μD) (hμA : Carrier.Hom (Q.tensor Q) Q μA)
  (huD : Carrier.Hom (Carrier.unitC F) P uD) (huA : Carrier.Hom (Carrier.unitC F) Q uA)
  (hr : Carrier.Hom (P.tensor P) (P.tensor P) r) (hs : Carrier.Hom (P.tensor Q) (Q.tensor P) s)
  (hu : Carrier.Hom (Q.tensor P) (P.tensor Q) u)
  (L : SHostMatrixLaws μD μA uD uA r s u) (π : SHostPasses R (V := V) P Q)

/-- **The opened product of `P ⊗ Q` is the chart product read through `φ`** (Lemma 15.16), for a
product matrix `μZ` of `P ⊗ Q` equal to `(μ_P ⊗ μ_Q)(I ⊗ u ⊗ I)`. -/
theorem carrierMul_eq_hostProd {μZ : Matrix (X × Y) ((X × Y) × (X × Y)) ℂ}
    (hμZ : Carrier.Hom ((P.tensor Q).tensor (P.tensor Q)) (P.tensor Q) μZ)
    (pPP_QQ : CPass R V ((P.tensor P).tensor (Q.tensor Q)))
    (pP_PQQ : CPass R V (P.tensor (P.tensor (Q.tensor Q))))
    (pP_QPQ : CPass R V (P.tensor (Q.tensor (P.tensor Q))))
    (pPQ_PQ : CPass R V ((P.tensor Q).tensor (P.tensor Q)))
    (pP_PQ_Q : CPass R V (P.tensor ((P.tensor Q).tensor Q)))
    (pP_QP_Q : CPass R V (P.tensor ((Q.tensor P).tensor Q)))
    (hchain : μZ = (μD ⊗ₖ (1 : Matrix Y Y ℂ)) * ((1 : Matrix (X × X) (X × X) ℂ) ⊗ₖ μA) *
      Carrier.assocMat X X (Y × Y) * ((1 : Matrix X X ℂ) ⊗ₖ (Carrier.assocMat X Y Y)ᴴ) *
      ((1 : Matrix X X ℂ) ⊗ₖ (u ⊗ₖ (1 : Matrix Y Y ℂ))) *
      ((1 : Matrix X X ℂ) ⊗ₖ Carrier.assocMat Y X Y) * (Carrier.assocMat X Y (X × Y))ᴴ) :
    (carrierTensorIso R (P.tensor Q) (P.tensor Q) hV hp π.pPQ π.pPQ pPQ_PQ).hom ≫
        carrierHom R hV hp hμZ pPQ_PQ π.pPQ =
      ((carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv ▷ FO R hV hp (P.tensor Q) π.pPQ) ≫
      ((FO R hV hp P π.pP ⊗ FO R hV hp Q π.pQ) ◁ (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv) ≫
      hostProd (openedCarrierProd P hμD π.pP π.pPP) (openedCarrierProd Q hμA π.pQ π.pQQ)
        (tensorOpened R hV hp hu π.pQ π.pP π.pQP π.pP π.pQ π.pPQ) ≫
      (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom := by
  rw [hostProd_comp_tensorIso hμD hμA hu π pPP_QQ pP_PQQ pP_QPQ pPQ_PQ pP_PQ_Q pP_QP_Q]
  unfold tripleL
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp]
  congr 1
  apply carrierHom_congr
  rw [hchain]
  simp only [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine
