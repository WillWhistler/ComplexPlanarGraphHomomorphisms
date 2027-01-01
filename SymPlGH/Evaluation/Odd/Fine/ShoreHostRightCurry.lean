module

public import SymPlGH.Evaluation.Odd.Fine.ShoreHostCurry

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host map on the curry of a right position (Section 15)

Section 15 (for a right position `k`, with `s:= z^R_k`, the curry `u_s` in
`E_p` of the right multiplication by `s` on `M`; the right multiplication by its point on `M = zW` is read by
merging that slot and capping the passage at the output point).

* `curryOf_unitRight`: in a monoidal category, the curry of the right multiplication by an
  endomorphism `w` of the unit on `M`, against the unit `c • coev_M` of `E`, is
  `c • coev_M (r_M(w) ⊗ 1)`;
* `hostMap_unitRightCurry`: the host map sends the curry `u_w` of `r_M(w)` on the cut wire
  `M = pW` to `c • (U F(cup) l(p) Φ⁻¹ (r_W(w) ▷ F(Q)) Φ F(G)^*)`: the middle action of `w` on
  `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` at the cup, cut by `p` and read in the chart.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The curry of a right multiplication by an endomorphism of the unit**:
`curry((λ_M) r_M(w)) = c • coev_M (r_M(w) ⊗ 1)` for the unit `c • coev_M` of `E = M Mᵛ`. -/
theorem curryOf_unitRight {A : EndAlgebra d} (c : ℂ) (coev : 𝟙_ C ⟶ A.M ⊗ A.Md)
    (hunit : A.unit = c • coev) (w : 𝟙_ C ⟶ 𝟙_ C) :
    EndAlgebra.FrobeniusProbe.curryOf (A := A) ((λ_ A.M).hom ≫ unitRight w A.M) =
      c • (coev ≫ (unitRight w A.M ▷ A.Md)) := by
  unfold EndAlgebra.FrobeniusProbe.curryOf
  rw [hunit, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  rw [MonoidalCategory.comp_whiskerRight]
  simp only [← Category.assoc]
  congr 1
  monoidal

end Monoidal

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

include hcapG hcupG in
/-- **The host map on the curry of a right multiplication** (Section 15): for an endomorphism
`w` of the unit, the host map sends the curry of `r_M(w)` on the cut wire `M = pW` (unit
`c coev_M`) to `c` times the middle action of `w` on `F(P) ⊗ F(Q) ≅ F(P ⊗ Q)` at the opened cup, cut
on the left by `p` and read through the chart. -/
theorem hostMap_unitRightCurry (c : ℂ) (w : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _) :
    EndAlgebra.FrobeniusProbe.curryOf
        (A := BimCat.cutEnd z hz (carrierData R P hV hp pP).letter hidem hstar c)
        ((λ_ (BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar)).hom ≫
          unitRight w (BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar)) ≫
      hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR H hG pH z hz hidem hstar =
    c • ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ ≫
      unitLeft (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter ≫
      (carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
      (unitRight w (carrierData R P hV hp pP).letter ▷ (carrierData R Q hV hp pQ).letter) ≫
      (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫ BimCat.adj (carrierHom R hV hp hG pH pPQ)) := by
  set W := (carrierData R P hV hp pP).letter with hW
  set ι := BimCat.cutι z hz W hidem hstar with hι
  set Dd := dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
    pQ_PQ snakeL snakeR with hDd
  set Φ := carrierTensorIso R P Q hV hp pP pQ pPQ with hΦd
  set G := carrierHom R hV hp hG pH pPQ with hGd
  have hD : W.dualCoev ≫ (W ◁ Dd) = (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ ≫
      Φ.inv :=
    dualCarrierHom_coev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR hcapG hcupG
  have hcoev := cutCoev_incl (R := R) (hV := hV) (hp := hp) (P := P) (pP := pP) (z := z) (hz := hz)
    (hidem := hidem) (hstar := hstar)
  have hcur : EndAlgebra.FrobeniusProbe.curryOf (A := BimCat.cutEnd z hz W hidem hstar c)
      ((λ_ (BimCat.cutObj z hz W hidem hstar)).hom ≫ unitRight w (BimCat.cutObj z hz W hidem hstar)) =
      c • ((BimCat.cutObj z hz W hidem hstar).dualCoev ≫
        (unitRight w (BimCat.cutObj z hz W hidem hstar) ▷ BimCat.dualObj (BimCat.cutObj z hz W hidem hstar))) :=
    curryOf_unitRight (A := BimCat.cutEnd z hz W hidem hstar c) c _ rfl w
  refine (congrArg (fun t => t ≫ hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P
    pP_QP pQP_Q pQ_PQ snakeL snakeR H hG pH z hz hidem hstar) hcur).trans ?_
  rw [Linear.smul_comp]
  congr 1
  change ((BimCat.cutObj z hz W hidem hstar).dualCoev ≫
      (unitRight w (BimCat.cutObj z hz W hidem hstar) ▷ _)) ≫
      ((ι ⊗ₘ (BimCat.conjHom ι ≫ Dd)) ≫ Φ.hom) ≫ BimCat.adj G = _
  have e1 : (unitRight w (BimCat.cutObj z hz W hidem hstar) ▷ _) ≫ (ι ⊗ₘ (BimCat.conjHom ι ≫ Dd)) =
      (ι ⊗ₘ BimCat.conjHom ι) ≫ (W ◁ Dd) ≫ (unitRight w W ▷ _) := by
    simp only [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [unitRight_natural]
  have e2 : Φ.inv ≫ (unitLeft (BimCat.centralUnit z hz) W ▷ (carrierData R Q hV hp pQ).letter) =
      unitLeft (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter ≫ Φ.inv := by
    rw [unitLeft_whiskerRight, unitLeft_natural]
    rfl
  calc ((BimCat.cutObj z hz W hidem hstar).dualCoev ≫
        (unitRight w (BimCat.cutObj z hz W hidem hstar) ▷ _)) ≫
        ((ι ⊗ₘ (BimCat.conjHom ι ≫ Dd)) ≫ Φ.hom) ≫ BimCat.adj G
      = ((BimCat.cutObj z hz W hidem hstar).dualCoev ≫ (ι ⊗ₘ BimCat.conjHom ι)) ≫ (W ◁ Dd) ≫
          (unitRight w W ▷ _) ≫ Φ.hom ≫ BimCat.adj G := by
        simp only [Category.assoc]
        rw [reassoc_of% e1]
    _ = W.dualCoev ≫ (W ◁ Dd) ≫ (unitLeft (BimCat.centralUnit z hz) W ▷ _) ≫
          (unitRight w W ▷ _) ≫ Φ.hom ≫ BimCat.adj G := by
        rw [hcoev, Category.assoc, ← MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by
        rw [reassoc_of% hD, reassoc_of% e2]

end Resolution

end SymPlGH.Evaluation.Odd
