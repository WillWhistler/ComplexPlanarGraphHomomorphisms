module

public import SymPlGH.Paper.Section15PairsOfLoopsConjCutCarrier
public import SymPlGH.Paper.Section15CentreRefinedCut

/-!
# Lemma 15.66: the products of `J′` and of `J` on the pairs of copies at a refined cut

At a refinement `I` of a fine cut, the structure maps of the carried cut are the realizations `I.B.map` of those of
the fine cut. A map `mC` of the fine cut that opens to a carrier map with the conjugate matrix of the raw product of
pairs, and that is realizable, agrees with the raw product after `(𝖡 ⊗ 𝖡) J ⊗ J` at the fine cut
(`pairMulRaw_conj_agree`), hence after the realized `(𝖡 ⊗ 𝖡) J ⊗ J` at the refined cut
(`Refinement.map_conjPairMul_agree`, from `wordBridge_map_agree_after`). The pairs `c_i ⊗ c_j` of copies of the centre in the vacuum, with the pair in
`J`, lie in the realized `(𝖡 ⊗ 𝖡) J`, so the two products agree on `(c_i ⊗ c_j) ⊗ t` for every `t` in `J`
(`Refinement.map_conjPairMul_copies`).

Paper: Lemma 15.66.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces SymPlGH.TwoSorted SymPlGH.Paper.Section15Steps

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T} {d : FineCodeData X CR CL}
  {c : FineCut d}


section Bridge

variable {𝕂 𝕂' : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] [Ring 𝕂'] [Algebra ℂ 𝕂'] [StarRing 𝕂']
  {F : RefFrobenius 𝕂} {F' : RefFrobenius 𝕂'} {L : Type} {A : L → BimCat F} {A' : L → BimCat F'}
  {R : PositiveRead (BalObj.monoidalDagger A)} {R' : PositiveRead (BalObj.monoidalDagger A')}

/-- **An agreement after `(f₂ ⊗ f₂) f₁ ⊗ f₁` is realized**: realizable maps that agree after the realizable
`((f₁ ≫ (f₂ ⊗ f₂)) ⊗ f₁)` have realizations that agree after the realized one. -/
theorem wordBridge_map_agree_after (B : WordBridge A A' R R') {Q Z : BalObj A} {f₁ : Q ⊗ Q ⟶ Q ⊗ Q} {f₂ : Q ⟶ Q}
    {m m' : (Q ⊗ Q) ⊗ (Q ⊗ Q) ⟶ Z} (h₁ : B.Nat f₁) (h₂ : B.Nat f₂) (hm : B.Nat m) (hm' : B.Nat m')
    (e : ((f₁ ≫ (f₂ ⊗ₘ f₂)) ⊗ₘ f₁) ≫ m = ((f₁ ≫ (f₂ ⊗ₘ f₂)) ⊗ₘ f₁) ≫ m') :
    ((B.map f₁ h₁ ≫ (B.map f₂ h₂ ⊗ₘ B.map f₂ h₂)) ⊗ₘ B.map f₁ h₁) ≫ B.map m hm =
      ((B.map f₁ h₁ ≫ (B.map f₂ h₂ ⊗ₘ B.map f₂ h₂)) ⊗ₘ B.map f₁ h₁) ≫ B.map m' hm' := by
  rw [B.fold_tensorHom h₂ h₂, B.fold_comp h₁ _, B.fold_tensorHom _ h₁, B.fold_comp _ hm, B.fold_comp _ hm']
  exact B.map_eq _ _ e

end Bridge

namespace Refinement

variable (I : Refinement c)

/-- **The products of `J′` and of `J` agree after the realized `(𝖡 ⊗ 𝖡) J ⊗ J` at the refined cut.** -/
theorem map_conjPairMul_agree
    (mC : (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ (c.strands.hostObj ⊗ c.strands.hostObj) ⟶
      c.strands.hostObj ⊗ c.strands.hostObj)
    (gC : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost)
    (hgC : PassedCarrier.mat gC = entryConj (PassedCarrier.mat c.cPairMulRaw)) (hopen : c.Op mC gC)
    (hnat : I.B.Nat mC) :
    (((FineCut.carriedVacuum I.hB I.hmin).jUncutRange ≫
        ((FineCut.carriedVacuum I.hB I.hmin).V.e ⊗ₘ (FineCut.carriedVacuum I.hB I.hmin).V.e)) ⊗ₘ
        (FineCut.carriedVacuum I.hB I.hmin).jUncutRange) ≫ I.B.map mC hnat =
      (((FineCut.carriedVacuum I.hB I.hmin).jUncutRange ≫
        ((FineCut.carriedVacuum I.hB I.hmin).V.e ⊗ₘ (FineCut.carriedVacuum I.hB I.hmin).V.e)) ⊗ₘ
        (FineCut.carriedVacuum I.hB I.hmin).jUncutRange) ≫
        (FineCut.carriedCrossings I.hB I.hmin).toCutCrossingsCore.pairMulRaw := by
  have H := FineCut.carriedVacuum_data I.hB I.hmin
  rw [FineCut.carried_jUncutRange I.hB I.hmin, H.e, FineCut.carried_pairMulRaw I.hB I.hmin]
  exact wordBridge_map_agree_after I.B _ _ _ _ (pairMulRaw_conj_agree c mC gC hgC hopen)

/-- **The products of `J′` and of `J` agree on the pairs of copies of the centre**: for copies `c_i` in the vacuum
whose pairs lie in `J`, and `t` in `J`, `((c_i ⊗ c_j) ⊗ t) mC = ((c_i ⊗ c_j) ⊗ t) v` at the refined cut. -/
theorem map_conjPairMul_copies {nc : ℕ}
    (copy : Fin nc → (𝟙_ (BalObj (openedLetters I.Dl)) ⟶ (FineCut.carriedStrands I.hB).hostObj))
    (mC : (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ (c.strands.hostObj ⊗ c.strands.hostObj) ⟶
      c.strands.hostObj ⊗ c.strands.hostObj)
    (gC : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost)
    (hgC : PassedCarrier.mat gC = entryConj (PassedCarrier.mat c.cPairMulRaw)) (hopen : c.Op mC gC)
    (hnat : I.B.Nat mC)
    (hc : ∀ i, copy i ≫ (FineCut.carriedVacuum I.hB I.hmin).V.e = copy i)
    (hcJ : ∀ i j, ptensor (copy i) (copy j) ≫ (FineCut.carriedVacuum I.hB I.hmin).jUncutRange =
      ptensor (copy i) (copy j))
    (i j : Fin nc) (t : 𝟙_ (BalObj (openedLetters I.Dl)) ⟶
      (FineCut.carriedStrands I.hB).hostObj ⊗ (FineCut.carriedStrands I.hB).hostObj)
    (ht : t ≫ (FineCut.carriedVacuum I.hB I.hmin).jUncutRange = t) :
    ptensor (ptensor (copy i) (copy j)) t ≫ I.B.map mC hnat =
      ptensor (ptensor (copy i) (copy j)) t ≫ (FineCut.carriedCrossings I.hB I.hmin).toCutCrossingsCore.pairMulRaw := by
  have hp : ptensor (copy i) (copy j) ≫ ((FineCut.carriedVacuum I.hB I.hmin).jUncutRange ≫
      ((FineCut.carriedVacuum I.hB I.hmin).V.e ⊗ₘ (FineCut.carriedVacuum I.hB I.hmin).V.e)) =
      ptensor (copy i) (copy j) := by
    rw [← Category.assoc, hcJ, ptensor_comp, hc, hc]
  have hpt : ptensor (ptensor (copy i) (copy j)) t =
      ptensor (ptensor (copy i) (copy j)) t ≫ (((FineCut.carriedVacuum I.hB I.hmin).jUncutRange ≫
        ((FineCut.carriedVacuum I.hB I.hmin).V.e ⊗ₘ (FineCut.carriedVacuum I.hB I.hmin).V.e)) ⊗ₘ
        (FineCut.carriedVacuum I.hB I.hmin).jUncutRange) := by
    rw [ptensor_comp, hp, ht]
  rw [hpt, Category.assoc, Category.assoc, map_conjPairMul_agree I mC gC hgC hopen hnat]
  rfl

end Refinement

end SymPlGH.Paper.Section15
