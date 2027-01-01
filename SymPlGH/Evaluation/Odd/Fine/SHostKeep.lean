module

public import SymPlGH.Evaluation.Odd.Fine.SHostAssembly

/-!
# The opened S-host keeps a natural family of curries (Section 15)

Section 15 (the `p`-corner of `F(c^S)` is a passage of `P_p:= p calA` through `E_p`; on
the corner `pWp (pWp)^v = pK ⊗ End(U Y)` it is `I ⊗ U c^ U^*`).

At a passing component, for the opened S-host `φ (I ⊗ F(s))(F(r) ⊗ I) φ⁻¹` of `calA = F(D_L)` through
`F(D_L ⊗ A_R)`, a carrier `Y_S` with a natural map `t : Y_S → D_L ⊗ A_R` and a natural passage
`c~ : D_L ⊗ Y_S → Y_S ⊗ D_L`:

* `shostPassage_keep`: if `(I ⊗ s)(r ⊗ I)(1 ⊗ t) = (t ⊗ 1) c~` on matrices (with the associators of the
  carriers), then the opened S-host keeps `F(t)` and acts on it as the opening of `c~`:
  `(1 ⊗ F(t)) c_S = Φ F(c~) Φ⁻¹ (F(t) ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} {R : F.SlotResolution sort k} {r₀ : ℕ} {V : Matrix (Fin k) (Fin r₀) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {P : F.Carrier X} {Q : F.Carrier Y} {μD : Matrix X (X × X) ℂ} {μA : Matrix Y (Y × Y) ℂ}
  {uD : Matrix X Unit ℂ} {uA : Matrix Y Unit ℂ} {r : Matrix (X × X) (X × X) ℂ}
  {s : Matrix (Y × X) (X × Y) ℂ} {u : Matrix (X × Y) (Y × X) ℂ}
  {hμD : Carrier.Hom (P.tensor P) P μD} {hμA : Carrier.Hom (Q.tensor Q) Q μA}
  {huD : Carrier.Hom (Carrier.unitC F) P uD} {huA : Carrier.Hom (Carrier.unitC F) Q uA}
  {hr : Carrier.Hom (P.tensor P) (P.tensor P) r} {hs : Carrier.Hom (P.tensor Q) (Q.tensor P) s}
  {hu : Carrier.Hom (Q.tensor P) (P.tensor Q) u}
  {L : SHostMatrixLaws μD μA uD uA r s u} {π : SHostPasses R (V := V) P Q}

/-- **The opened S-host keeps a natural family of curries** (Section 15): if on matrices
`a_(X,Y,X) (1 ⊗ s) a_(X,X,Y)^* (r ⊗ 1) a_(X,X,Y) (1 ⊗ t) = (t ⊗ 1) c~`, then
`(1 ⊗ F(t)) c_S = Φ F(c~) Φ⁻¹ (F(t) ⊗ 1)`. -/
theorem shostPassage_keep {Ys : Type} [Fintype Ys] [DecidableEq Ys] (Yc : F.Carrier Ys)
    (pY : CPass R V Yc) (pPY : CPass R V (P.tensor Yc)) (pYP : CPass R V (Yc.tensor P))
    {t : Matrix (X × Y) Ys ℂ} (ht : Carrier.Hom Yc (P.tensor Q) t)
    {ct : Matrix (Ys × X) (X × Ys) ℂ} (hct : Carrier.Hom (P.tensor Yc) (Yc.tensor P) ct)
    (hmat : Carrier.assocMat X Y X * ((1 : Matrix X X ℂ) ⊗ₖ s) * (Carrier.assocMat X X Y)ᴴ *
        (r ⊗ₖ (1 : Matrix Y Y ℂ)) * Carrier.assocMat X X Y * ((1 : Matrix X X ℂ) ⊗ₖ t) =
      (t ⊗ₖ (1 : Matrix X X ℂ)) * ct) :
    (FO R hV hp P π.pP ◁ carrierHom R hV hp ht pY π.pPQ) ≫ (shostPassage hr hs L π).map =
      tensorOpened R hV hp hct π.pP pY pPY pY π.pP pYP ≫
        (carrierHom R hV hp ht pY π.pPQ ▷ FO R hV hp P π.pP) := by
  apply (cancel_mono (carrierTensorIso R (P.tensor Q) P hV hp π.pPQ π.pP π.pPQ_P).hom).mp
  rw [shostPassage_map]
  unfold conjPass hostPass
  have eL : ((carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom ▷ FO R hV hp P π.pP) ≫
      (carrierTensorIso R (P.tensor Q) P hV hp π.pPQ π.pP π.pPQ_P).hom =
      tripleL R hV hp P Q P π.pP π.pQ π.pP π.pPQ π.pPQ_P := rfl
  have eR : (FO R hV hp P π.pP ◁ (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom) ≫
      (carrierTensorIso R P (P.tensor Q) hV hp π.pP π.pPQ π.pP_PQ).hom =
      tripleR R hV hp P P Q π.pP π.pP π.pQ π.pPQ π.pP_PQ := rfl
  simp only [Category.assoc]
  rw [eL, push_assocInv P Q P π.pP π.pQ π.pP π.pPQ π.pQP π.pPQ_P π.pP_QP,
    reassoc_of% (push_whiskerLeft P hs π.pP π.pP π.pQ π.pPQ π.pQ π.pP π.pQP π.pP_PQ π.pP_QP),
    reassoc_of% (push_assoc P P Q π.pP π.pP π.pQ π.pPP π.pPQ π.pPP_Q π.pP_PQ),
    reassoc_of% (push_whiskerRight Q hr π.pP π.pP π.pPP π.pP π.pP π.pPP π.pQ π.pPP_Q π.pPP_Q),
    reassoc_of% (push_assocInv P P Q π.pP π.pP π.pQ π.pPP π.pPQ π.pPP_Q π.pP_PQ)]
  rw [← eR]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).inv
      (carrierTensorIso R P Q hV hp π.pP π.pQ π.pPQ).hom, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp,
    reassoc_of% (nat_right P ht π.pP pY π.pPQ pPY π.pP_PQ)]
  unfold tensorOpened
  simp only [Category.assoc]
  rw [nat_left P ht pY π.pPQ π.pP pYP π.pPQ_P, Iso.inv_hom_id_assoc]
  simp only [carrierHom_comp]
  congr 1
  apply carrierHom_congr
  simp only [Matrix.mul_assoc] at hmat ⊢
  exact hmat

end SymPlGH.Evaluation.Odd.Fine
