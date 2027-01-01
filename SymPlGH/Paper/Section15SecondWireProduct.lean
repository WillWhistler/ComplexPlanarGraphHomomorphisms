module

public import SymPlGH.Paper.Section15SecondWirePsi

/-!
# Lemma 15.68 for `J′`: the product of the reads of the lift past `V`

The object of `J′` sits in its lift at the place by a map `w : X → l(p_c) X^♮` with `ψ (w ⊗ 1) = c_{X,Vᵛ}` on the cut
leg (`psi_corner`). Such a map is determined by `ψ` (`placeMap_eq_zero`), so it is compatible with the lifts of the
maps of `𝔉₀` and with the identification of the lift of `X ⊗ X` with the product of the lifts.

Paper: Lemma 15.68; Lemma 15.43(iv), (L2), (L3).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Place

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : SymPlGH.Evaluation.Odd.Record.ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period}
  {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {M : pair.ShoreMatrices C finite S.charts} {pc : CodeFamily.Tup (shoreFamily M) bundleSort → ℂ}
  {Xo : Type} [Fintype Xo] [DecidableEq Xo]
  {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T)) × Xo)
    (Xo × (CodeFamily.Tup (shoreFamily M) bundleSort × strType q (padded T))) ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "Gh" => CodeFamily.Tup (shoreFamily M) bundleSort × strType q [false]
local notation "QW" => returning (shoreKindCharts M) bundleSort pc [false]

/-- The left action of a list on the cut of `𝒩 ⊗ Vᵛ` returning to the place: the place itself acts as `1`, the other
lists as `0`. -/
theorem adjLeft_single_returning (hpc : IsPlace M bundleSort pc) (g : G) :
    adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (bpt g) * QW = pc g • QW := by
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  have hQd : QW = adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc *
      legHs (shoreKindCharts M) bundleSort pc := rfl
  have hd : ∀ η, listLeft (shoreFamily M) bundleSort η = Matrix.diagonal η :=
    leftMulM_bundleSort (shoreFamily_mixedLiteral (M := M))
  have e2 : adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (bpt g) *
      adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc =
      pc g • adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort pc := by
    unfold adjLeft
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hd, hd, Matrix.diagonal_mul_diagonal, ← Matrix.smul_kronecker]
    congr 1
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, hc₀, bpt, Pi.single_apply]
    by_cases hij : i = j <;> by_cases hi : i = g <;> by_cases hg : g = c₀ <;> simp [hij, hi, hg] <;>
      (intros; simp_all)
  rw [hQd, ← Matrix.mul_assoc, e2, Matrix.smul_mul]

/-- **A map into the lift at the place is determined by `ψ` on the cut leg**: if `r(p_c) D = D` and
`ψ (D ⊗ 1) (1 ⊗ Q) = 0`, `Q` the cut of `𝒩 ⊗ Vᵛ` returning to the place, then `D = 0`. -/
theorem placeMap_eq_zero (hpc : IsPlace M bundleSort pc) (hQ : QW ≠ 0)
    (Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX) {Z : Type} [Fintype Z] [DecidableEq Z]
    (Dm : Matrix Y.Λ.L Z ℂ) (hD : Y.Λ.bim.r pc * Dm = Dm)
    (h : Y.Λ.ψ * (Dm ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ QW) = 0) : Dm = 0 := by
  have hM := shoreFamily_mixedLiteral (M := M)
  have hQh : legHs (shoreKindCharts M) bundleSort pc * QW = QW := (returning_place_facts hpc [false]).2.2.2
  have h1 : Y.Λ.ψᴴ * Y.Λ.ψ * (Dm ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ QW) = 0 := by
    have := congrArg (Y.Λ.ψᴴ * ·) h
    simpa only [Matrix.mul_assoc, Matrix.mul_zero] using this
  have key : Y.Λ.ψᴴ * Y.Λ.ψ * (Dm ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Z Z ℂ) ⊗ₖ QW) =
      balanceWith bundleSort Y.Λ.bim.r (adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort) *
        (Dm ⊗ₖ QW) := by
    rw [Y.Λ.ψ_source, Matrix.mul_assoc _ ((1 : Matrix Y.Λ.L Y.Λ.L ℂ) ⊗ₖ _), ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, hQh]
  rw [key, balanceWith_bundle hM, Matrix.sum_mul] at h1
  have e : ∀ g : G, (Y.Λ.bim.r (bpt g) ⊗ₖ adjLeft (Y := strType q [false]) (shoreFamily M) bundleSort (bpt g)) *
      (Dm ⊗ₖ QW) = pc g • ((Y.Λ.bim.r (bpt g) * Dm) ⊗ₖ QW) := by
    intro g
    rw [← Matrix.mul_kronecker_mul, adjLeft_single_returning hpc g, Matrix.kronecker_smul]
  simp only [e] at h1
  have hsum : ∑ g : G, pc g • ((Y.Λ.bim.r (bpt g) * Dm) ⊗ₖ QW) = (Y.Λ.bim.r pc * Dm) ⊗ₖ QW := by
    have hr := Y.Λ.bim.isRightActionOf
    rw [hr.expand pc, Matrix.sum_mul, ← sum_kron_const]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.smul_mul, Matrix.smul_kronecker]
  rw [hsum, hD] at h1
  obtain ⟨a, b, hab⟩ : ∃ a b, QW a b ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hQ (Matrix.ext hcon)
  ext l z
  have k := congrFun (congrFun h1 (l, a)) (z, b)
  simp only [Matrix.kroneckerMap_apply, Matrix.zero_apply] at k
  rcases mul_eq_zero.mp k with k | k
  · simpa using k
  · exact absurd k hab


/-- **The place map is compatible with the lifts of maps** (Lemma 15.43, (L2), (L3)): for the lift `m^♮` of a map
`m : X'' → X` and maps `w, w''` of the objects into their lifts at the place with `ψ (w ⊗ 1) = c` on the cut leg,
`c` the cut passages through `Vᵛ`, natural for `m`, `m^♮ w'' = w m`. -/
theorem lift_placeMap (hpc : IsPlace M bundleSort pc) (hQ : QW ≠ 0)
    {Xo'' : Type} [Fintype Xo''] [DecidableEq Xo'']
    {cX'' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo'') (Xo'' × (G × strType q (padded T))) ℂ}
    {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {Y'' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo'' cX''}
    {m : Matrix Xo Xo'' ℂ} {ml : Matrix Y.Λ.L Y''.Λ.L ℂ} (hml : IsLiftOf Y'' Y m ml)
    {w : Matrix Y.Λ.L Xo ℂ} {w'' : Matrix Y''.Λ.L Xo'' ℂ}
    {cF : Matrix (Gh × Xo) (Xo × Gh) ℂ} {cF'' : Matrix (Gh × Xo'') (Xo'' × Gh) ℂ}
    (hψ : Y.Λ.ψ * (w ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) = (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF)
    (hψ'' : Y''.Λ.ψ * (w'' ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo'' Xo'' ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix Xo'' Xo'' ℂ)) * cF'')
    (hnat : cF * (m ⊗ₖ (1 : Matrix Gh Gh ℂ)) = ((1 : Matrix Gh Gh ℂ) ⊗ₖ m) * cF'')
    (hw : Y.Λ.bim.r pc * w = w) (hw'' : Y''.Λ.bim.r pc * w'' = w'') :
    ml * w'' = w * m := by
  rw [← sub_eq_zero]
  refine placeMap_eq_zero hpc hQ Y _ ?_ ?_
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← (hml.1 pc).2, Matrix.mul_assoc, hw'', ← Matrix.mul_assoc, hw]
  · have e1 : Y.Λ.ψ * ((ml * w'') ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo'' Xo'' ℂ) ⊗ₖ QW) =
        (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF * (m ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
      rw [show (ml * w'') ⊗ₖ (1 : Matrix Gh Gh ℂ) = (ml ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (w'' ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], ← Matrix.mul_assoc, hml.2.2, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Matrix.mul_assoc Y''.Λ.ψ, hψ'', ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
      rw [show QW ⊗ₖ m = (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * ((1 : Matrix Gh Gh ℂ) ⊗ₖ m) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
      rw [Matrix.mul_assoc, ← hnat, ← Matrix.mul_assoc]
    have e2 : Y.Λ.ψ * ((w * m) ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo'' Xo'' ℂ) ⊗ₖ QW) =
        (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF * (m ⊗ₖ (1 : Matrix Gh Gh ℂ)) := by
      rw [show (w * m) ⊗ₖ (1 : Matrix Gh Gh ℂ) = (w ⊗ₖ (1 : Matrix Gh Gh ℂ)) * (m ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], Matrix.mul_assoc, Matrix.mul_assoc,
        show (m ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo'' Xo'' ℂ) ⊗ₖ QW) =
          ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) * (m ⊗ₖ (1 : Matrix Gh Gh ℂ)) by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one, Matrix.one_mul]]
      simp only [← Matrix.mul_assoc]
      rw [hψ]
    have hs : (ml * w'' - w * m) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
        (ml * w'') ⊗ₖ (1 : Matrix Gh Gh ℂ) - (w * m) ⊗ₖ (1 : Matrix Gh Gh ℂ) := by
      ext a b; simp [sub_mul]
    rw [hs, Matrix.mul_sub, Matrix.sub_mul, e1, e2, sub_self]


/-- **The place map is compatible with the lift of a juxtaposition** (Lemma 15.43, (L2), (L3)): for the identification
`U` of the lift of `X ⊗ X'` with the product of the lifts and maps `w, w', w''` of the objects into their lifts at the
place with `ψ (w ⊗ 1) = c` on the cut leg, the cut passage of `X ⊗ X'` being made letter by letter,
`U w'' = w ⊗ w'`. -/
theorem productLift_placeMap (hpc : IsPlace M bundleSort pc) (hQ : QW ≠ 0)
    {Xo' : Type} [Fintype Xo'] [DecidableEq Xo']
    {cX' : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo') (Xo' × (G × strType q (padded T))) ℂ}
    {cX₂ : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × (Xo × Xo')) ((Xo × Xo') × (G × strType q (padded T))) ℂ}
    {Y : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo cX}
    {Y' : PlaceLift (M := M) (sort := bundleSort) (pc := pc) Xo' cX'}
    {Y₂ : PlaceLift (M := M) (sort := bundleSort) (pc := pc) (Xo × Xo') cX₂}
    {U : Matrix (Y.Λ.L × Y'.Λ.L) Y₂.Λ.L ℂ} (hU : IsProductLift Y Y' Y₂ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) U)
    {w : Matrix Y.Λ.L Xo ℂ} {w' : Matrix Y'.Λ.L Xo' ℂ} {w₂ : Matrix Y₂.Λ.L (Xo × Xo') ℂ}
    {cF : Matrix (Gh × Xo) (Xo × Gh) ℂ} {cF' : Matrix (Gh × Xo') (Xo' × Gh) ℂ}
    {cF₂ : Matrix (Gh × (Xo × Xo')) ((Xo × Xo') × Gh) ℂ}
    (hψ : Y.Λ.ψ * (w ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo Xo ℂ) ⊗ₖ QW) = (QW ⊗ₖ (1 : Matrix Xo Xo ℂ)) * cF)
    (hψ' : Y'.Λ.ψ * (w' ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix Xo' Xo' ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix Xo' Xo' ℂ)) * cF')
    (hψ₂ : Y₂.Λ.ψ * (w₂ ⊗ₖ (1 : Matrix Gh Gh ℂ)) * ((1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) ⊗ₖ QW) =
      (QW ⊗ₖ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ)) * cF₂)
    (hcomp : ∀ a b x x', psiBlk cF₂ (a, b) (x, x') = psiBlk cF a x * psiBlk cF' b x')
    (hw : Y.Λ.bim.r pc * w = w) (hw' : Y'.Λ.bim.r pc * w' = w') (hwl' : Y'.Λ.bim.l pc * w' = w')
    (hw₂ : Y₂.Λ.bim.r pc * w₂ = w₂) :
    U * w₂ = w ⊗ₖ w' := by
  have hM := shoreFamily_mixedLiteral (M := M)
  obtain ⟨c₀, hc₀⟩ := place_eq_single M hpc
  -- the product of the two maps lies in the product over `𝒩`
  have hbal : U * Uᴴ * (w ⊗ₖ w') = w ⊗ₖ w' := by
    rw [hU.2.1, balanceWith_bundle hM, Matrix.sum_mul]
    have e : ∀ g : G, (Y.Λ.bim.r (bpt g) ⊗ₖ Y'.Λ.bim.l (bpt g)) * (w ⊗ₖ w') =
        if g = c₀ then w ⊗ₖ w' else 0 := by
      intro g
      have hr1 : Y.Λ.bim.r (bpt g) * Y.Λ.bim.r pc = if g = c₀ then Y.Λ.bim.r pc else 0 := by
        have k := rightAct_single_mul hM Y.Λ.bim.isRightActionOf g c₀
        have e : Y.Λ.bim.r pc = Y.Λ.bim.r (bpt c₀) := congrArg _ hc₀
        rw [e, k]; split_ifs with h <;> simp [h]
      have hl1 : Y'.Λ.bim.l (bpt g) * Y'.Λ.bim.l pc = if g = c₀ then Y'.Λ.bim.l pc else 0 := by
        have k := leftAct_single_mul hM Y'.Λ.bim.isLeftActionOf g c₀
        have e : Y'.Λ.bim.l pc = Y'.Λ.bim.l (bpt c₀) := congrArg _ hc₀
        rw [e, k]; split_ifs with h <;> simp [h]
      rw [← Matrix.mul_kronecker_mul]
      conv_lhs => rw [← hw, ← hwl', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hr1, hl1]
      by_cases hg : g = c₀
      · simp only [if_pos hg, hw, hwl']
      · simp [hg]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  -- `ψ₂` on `U^* (w ⊗ w')`
  have hA : Y₂.Λ.ψ * ((Uᴴ * (w ⊗ₖ w')) ⊗ₖ (1 : Matrix Gh Gh ℂ)) *
      ((1 : Matrix (Xo × Xo') (Xo × Xo') ℂ) ⊗ₖ QW) = (QW ⊗ₖ (1 : Matrix (Xo × Xo') (Xo × Xo') ℂ)) * cF₂ := by
    rw [productLift_psi_one hU, Matrix.mul_assoc (prodPsi Y Y'), ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      ← Matrix.mul_assoc U, hbal]
    refine psiBlk_ext fun ⟨a, b⟩ ⟨x, x'⟩ => ?_
    rw [psiBlk_kronR, psiBlk_kronL, psiBlk_mapL, hcomp]
    have h1 := congrArg (fun Z => psiBlk Z a x) hψ
    have h2 := congrArg (fun Z => psiBlk Z b x') hψ'
    simp only [psiBlk_kronR, psiBlk_kronL, psiBlk_mapL] at h1 h2
    have e : ∑ l : Y.Λ.L × Y'.Λ.L, (w ⊗ₖ w') l (x, x') • psiBlk (prodPsi Y Y') (a, b) l =
        (∑ l, w l x • psiBlk Y.Λ.ψ a l) * (∑ l', w' l' x' • psiBlk Y'.Λ.ψ b l') := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [psiBlk_prodPsi, Matrix.kroneckerMap_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [e, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  -- uniqueness at `Y₂`
  have hz : Uᴴ * (w ⊗ₖ w') - w₂ = 0 := by
    refine placeMap_eq_zero hpc hQ Y₂ _ ?_ ?_
    · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← productLift_adj_right hU, Matrix.mul_assoc,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, hw', hw₂]
    · have hs : (Uᴴ * (w ⊗ₖ w') - w₂) ⊗ₖ (1 : Matrix Gh Gh ℂ) =
          (Uᴴ * (w ⊗ₖ w')) ⊗ₖ (1 : Matrix Gh Gh ℂ) - w₂ ⊗ₖ (1 : Matrix Gh Gh ℂ) := by
        ext a b; simp [sub_mul]
      rw [hs, Matrix.mul_sub, Matrix.sub_mul, hA, hψ₂, sub_self]
  rw [sub_eq_zero] at hz
  rw [← hz, ← Matrix.mul_assoc, hbal]

end Place

end SymPlGH.Paper.Section15Steps
