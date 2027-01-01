module

public import SymPlGH.Paper.Section15BundlesLabelsActStringRead
public import SymPlGH.Paper.Section15BundlesLabelsActStringRealisable
public import SymPlGH.Paper.Section15BundlesPaidCharts
public import SymPlGH.Paper.Section15BundlesLegTensorRealisable
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramBank
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlaceGramRays

/-!
# Lemma 15.68: the slices of the action `υ_J` of the bundles of `J` and `J′` are realisable

Lemma 15.17 (a) (orthogonal realisable projections), Lemma 15.68, Section 13 (the powers rule).

An action `υ : Y → X̲ ⊗ Y` of a bundle `X̲` read through its realisation, `υ = κ X (ρ_X ⊗ 1)` with `X` realisable from
`(𝒪 ⊗ (Vᵛ V Vᵛ V)ⁿ) ⊗ Y` to `Y`, is a nonzero multiple of a member at the normalized chart of the bundle
(`bundleAct_mem_of_factor`): the sandwich by `ν^{-1/2} ρ_X` is `X (ν⁻¹ ρ_X ρ_X^* ⊗ 1)`, realisable. Its adjoint
coaction is then a nonzero multiple of a member (`bundleAdjAct_mem_of_factor`), so the Gram of its slices has finitely
many power rays at finite raw type (`famGram_finitePowerRays_of_adjMem`).

At the bundles of `J` and `J′`, with the doubled wire `Vᵛ V` read as the string of legs `[false, true]`
(`doubledWC`), this is the realisability of the slices of `υ_J`.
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
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **Finitely many power rays are kept by dividing by a nonzero scalar.** -/
theorem finitePowerRays_of_smul {H : Type} [Fintype H] [DecidableEq H] {T : Matrix H H ℂ} {s : ℂ} (hs : s ≠ 0)
    (h : FinitePowerRays (s • T)) : FinitePowerRays T := by
  unfold FinitePowerRays at h ⊢
  have e : (fun j : ℕ => projectiveRay ℂ ((s • T) ^ (j + 1))) = fun j : ℕ => projectiveRay ℂ (T ^ (j + 1)) := by
    funext j
    rw [smul_pow, SymPlGH.projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ hs)]
  rwa [e] at h

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

/-- **The Gram of the slices of an action whose adjoint coaction is a nonzero multiple of a member has finitely many
power rays** (Section 13, the powers rule), at isometric charts and finite raw type. -/
theorem famGram_finitePowerRays_of_adjMem (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (conj : D.presentation.field.K →+* D.presentation.field.K)
    (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
    {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y] {a n : ℕ} {uH : Fin a → Bool}
    {uY : Fin n → Bool} {pH : Fin a → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {pY : Fin n → (FramedCyclicPresentation.localPalette D period).PortCurrent}
    {AH : Matrix (Fin a → Fin q ⊕ Fin q) H ℂ} {CY : Matrix (Fin n → Fin q ⊕ Fin q) Y ℂ}
    (hAH : AHᴴ * AH = 1) (hCY : CYᴴ * CY = 1) (ρ : Matrix Y (H × Y) ℂ) {k : ℂ} (hk : k ≠ 0)
    (hN : k • (fun (cy : H × Y) y => (placeSlice ρ cy.1)ᴴ cy.2 y : Matrix (H × Y) Y ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank uY (Fin.append uH uY) pY
        (Fin.append pH pY) CY (orderedProductChart AH CY)) :
    FinitePowerRays (famGram (placeSlice ρ)) := by
  obtain ⟨Mi⟩ := Typed.exists_localComplexMirror C
  have e : (fun (cy : H × Y) y => (placeSlice (star k • ρ) cy.1)ᴴ cy.2 y : Matrix (H × Y) Y ℂ) =
      k • (fun (cy : H × Y) y => (placeSlice ρ cy.1)ᴴ cy.2 y : Matrix (H × Y) Y ℂ) := by
    ext cy y
    simp [placeSlice, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.smul_apply, star_mul']
  rw [← e] at hN
  have hG := placeGram_mem_bank (FramedCyclicPresentation.localPalette D period) Mi.placement Mi.edge Mi.left
    Mi.right conj keep hCY (star k • ρ) hN
  have hF := finitePowerRays_of_mem_bank (FramedCyclicPresentation.localPalette D period) hAH
    (C.finite_markedRays_of_rawType finite _) hG
  have hs : ∀ h, placeSlice (star k • ρ) h = star k • placeSlice ρ h := fun h => rfl
  have e2 : placeGram (star k • ρ) = (star k * k) • famGram (placeSlice ρ) := by
    ext h h'
    simp only [placeGram, famGram, hs, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [e2] at hF
  exact finitePowerRays_of_smul (mul_ne_zero (star_ne_zero.mpr hk) hk) hF

end Generic

section Bundles

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {positive : 0 < q} {d : FineCodeData M.X S.charts.right S.charts.left}
  {pc : (shoreFamily M).Tup bundleSort → ℂ} {hpc : IsPlace M bundleSort pc}
  (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
    (d := d) hpc)
  {Y : Type} [Fintype Y] [DecidableEq Y] (Yc : WordChart (FramedCyclicPresentation.localPalette D period) Y)
  {W : Word (Letter (FramedCyclicPresentation.localPalette D period))}

/-- **An action read through the realisation of a bundle is a nonzero multiple of a member at the normalized chart of
the bundle** (Lemma 15.57): for `υ = κ X (ρ_X ⊗ 1)` with `X` realisable, `(κ ν^{1/2})⁻¹ υ` sandwiched by
`ν^{-1/2} ρ_X ⊗ 1` is `X (ν⁻¹ ρ_X ρ_X^* ⊗ 1)`, realisable. -/
theorem bundleAct_mem_of_factor (hY : Yc.Realisable Yc 1) (hW : Yc.Fits W)
    (X : Matrix Y (((shoreFamily M).Tup bundleSort × strType q (realPow (wordLen B.X.word))) × Y) ℂ)
    (hX : ((bundleChart M (wordLen B.X.word)).tensor Yc).Realisable Yc X) {κ : ℂ} (hκ : κ ≠ 0)
    {υ : Matrix Y (B.L × Y) ℂ} (hυ : υ = κ • (X * (bundleRho M B ⊗ₖ (1 : Matrix Y Y ℂ)))) :
    (κ * (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)))⁻¹ • υ ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (bundleAmb M (wordLen B.X.word))) (shores W)) (shores W)
        (Fin.append (currents (bundleAmb M (wordLen B.X.word))) (currents W)) (currents W)
        (orderedProductChart (bundleChartA M B) (Yc.chartOn hW)) (Yc.chartOn hW) := by
  have hP : (bundleChart M (wordLen B.X.word)).Realisable (bundleChart M (wordLen B.X.word))
      (((bundleNu M B : ℝ) : ℂ)⁻¹ • (bundleRho M B * (bundleRho M B)ᴴ)) := (bundle_isRealisation M B).2.2.2
  have hX' := (hP.tensor hY).comp hX
  have hb := hX'.bank ((bundleAmb_fits M (wordLen B.X.word)).tensor hW) hW
  rw [WordChart.chartOn_tensor, shores_tensor, currents_tensor] at hb
  have hc : orderedProductChart (bundleChartA M B) (Yc.chartOn hW) =
      orderedProductChart (bundleAmbChart M (wordLen B.X.word)) (Yc.chartOn hW) *
        (bundleNormReal M B ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [orderedProductChart_mul_kronecker, Matrix.mul_one]
  have h2 := bank_of_sandwich (E := bundleNormReal M B ⊗ₖ (1 : Matrix Y Y ℂ)) (E' := (1 : Matrix Y Y ℂ))
    (X := (κ * (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)))⁻¹ • υ) (A := orderedProductChart (bundleAmbChart M
      (wordLen B.X.word)) (Yc.chartOn hW)) (B := Yc.chartOn hW) (by
    convert hb using 1
    rw [hυ, Matrix.one_mul]
    unfold bundleNormReal
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_smul, star_sqrtNu_inv, Matrix.conjTranspose_one,
      Matrix.smul_kronecker, Matrix.mul_smul, smul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [← sqrtNu_sq M B]
    field_simp [sqrtNu_ne M B, hκ]
    rw [Matrix.smul_kronecker, Matrix.mul_smul])
  rw [hc]
  simpa only [Matrix.mul_one] using h2

/-- **The Gram of the slices of an action read through the realisation of a bundle has finitely many power rays**
(Section 13, the powers rule), at finite raw type. -/
theorem bundleAdjAct_mem_of_factor (hY : Yc.Realisable Yc 1) (hW : Yc.Fits W)
    (X : Matrix Y (((shoreFamily M).Tup bundleSort × strType q (realPow (wordLen B.X.word))) × Y) ℂ)
    (hX : ((bundleChart M (wordLen B.X.word)).tensor Yc).Realisable Yc X) {κ : ℂ} (hκ : κ ≠ 0)
    {υ : Matrix Y (B.L × Y) ℂ} (hυ : υ = κ • (X * (bundleRho M B ⊗ₖ (1 : Matrix Y Y ℂ)))) :
    ∃ k : ℂ, k ≠ 0 ∧ k • (fun (cy : B.L × Y) y => (placeSlice υ cy.1)ᴴ cy.2 y : Matrix (B.L × Y) Y ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores W)
        (Fin.append (shores (bundleAmb M (wordLen B.X.word))) (shores W)) (currents W)
        (Fin.append (currents (bundleAmb M (wordLen B.X.word))) (currents W)) (Yc.chartOn hW)
        (orderedProductChart (bundleChartA M B) (Yc.chartOn hW)) := by
  refine ⟨star (κ * (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)))⁻¹,
    star_ne_zero.mpr (inv_ne_zero (mul_ne_zero hκ (sqrtNu_ne M B))), ?_⟩
  have h := local_adjoint C conj keep (bundleAct_mem_of_factor M B Yc hY hW X hX hκ hυ)
  rw [Matrix.conjTranspose_smul] at h
  have e : (fun (cy : B.L × Y) y => (placeSlice υ cy.1)ᴴ cy.2 y : Matrix (B.L × Y) Y ℂ) = υᴴ := by
    ext cy y
    rfl
  rw [e]
  exact h

end Bundles

section Doubled

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort
local notation "LC" => KindCharts.listChart (shoreKindCharts M) bundleSort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- **The doubled wire `Vᵛ V`** as the string of legs `[false, true]`. -/
def doubledWC : WordChart (FramedCyclicPresentation.localPalette D period) (Fin q × Fin q) :=
  ((shoreKindCharts M).legString [false, true]).reindex (doubledLegEquiv q)

/-- The word of the doubled wire: the pin word of its string. -/
abbrev doubledAmb : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  wordChartPinWord (doubledWC M).k fun i => ((doubledWC M).side i, (doubledWC M).current i)

theorem doubledAmb_fits : (doubledWC M).Fits (doubledAmb M) := WordChart.fits_wordChartPinWord _

/-- **The chart of the doubled wire** on its word. -/
abbrev doubledAmbChart : Matrix (Fin (len (doubledAmb M)) → Fin q ⊕ Fin q) (Fin q × Fin q) ℂ :=
  (doubledWC M).chartOn (doubledAmb_fits M)

theorem doubledAmbChart_iso : (doubledAmbChart M)ᴴ * doubledAmbChart M = 1 := WordChart.chartOn_iso _ _

theorem tensor_reindex_right {X Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Y']
    [DecidableEq Y'] (A : WordChart (FramedCyclicPresentation.localPalette D period) X)
    (B : WordChart (FramedCyclicPresentation.localPalette D period) Y) (e : Y' ≃ Y) :
    (A.tensor B).reindex ((Equiv.refl X).prodCongr e) = A.tensor (B.reindex e) := rfl

include C positive in
/-- The identity of the doubled wire is realisable. -/
theorem doubledWC_wire : (doubledWC M).Realisable (doubledWC M) 1 := by
  have h := ((legString_wire (M := M) C positive [false, true]).reindex_in (doubledLegEquiv q)).reindex_out
    (doubledLegEquiv q)
  refine h.of_eq ?_
  ext o i
  simp [Matrix.one_apply]

include xfer roots in
/-- **The insertion of the unit of `𝒪` beside a wire is realisable**: `y ↦ 𝟙 ⊗ y`. -/
theorem unitIns_bundle_realisable {Y : Type} [Fintype Y] [DecidableEq Y]
    {Yc : WordChart (FramedCyclicPresentation.localPalette D period) Y} (hY : Yc.Realisable Yc 1) :
    Yc.Realisable ((LC).tensor Yc) (unitIns (F := shoreFamily M) bundleSort Y) := by
  have hu := unitRealisable_kinds M xfer roots bundleSort
  refine (hY.unitLeft.comp (hu.tensor hY)).of_eq ?_
  ext ⟨g, y⟩ y'
  simp [unitIns, coordRelabel_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    frameUnit_bundle_apply (F := shoreFamily M), Fintype.sum_prod_type]
  split_ifs <;> simp

/-- **An action between strings of legs read on the doubled wire**: `F` from `𝒪 ⊗ T Vᵛ V` to `𝒪 ⊗ Vᵛ V`, after the
concatenation `ε_{T, Vᵛ V}` with the unit inserted before `Vᵛ V`, read by `𝟙^*` at the output. -/
def pairRead (T : List Bool) (F : Matrix (G × strType q [false, true]) (G × strType q (T ++ [false, true])) ℂ) :
    Matrix (Fin q × Fin q) ((G × strType q T) × (Fin q × Fin q)) ℂ :=
  ((unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))ᴴ * F *
      strConcat (shoreKindCharts M) bundleSort T [false, true] *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
        unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))).submatrix (doubledLegEquiv q)
    ((Equiv.refl (G × strType q T)).prodCongr (doubledLegEquiv q))

theorem pairRead_smul (T : List Bool) (c : ℂ)
    (F : Matrix (G × strType q [false, true]) (G × strType q (T ++ [false, true])) ℂ) :
    pairRead M T (c • F) = c • pairRead M T F := by
  unfold pairRead
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  rfl

include xfer roots conj keep positive in
/-- **The action between strings of legs read on the doubled wire is realisable** when `F` is: the unit insertions
(`unitRealisable_kinds`), the concatenation (`concatsRealisable_kinds`) and the adjoint of a unit insertion. -/
theorem pairRead_realisable (T : List Bool)
    {F : Matrix (G × strType q [false, true]) (G × strType q (T ++ [false, true])) ℂ}
    (hF : (shoreKindCharts M).Realisable bundleSort (T ++ [false, true]) [false, true] F) :
    (((LC).tensor (Ls T)).tensor (doubledWC M)).Realisable (doubledWC M) (pairRead M T F) := by
  have hLs := legString_wire (M := M) C positive [false, true]
  have hLT := WordChart.Realisable.one_tensor_one (listChart_wire (M := M) xfer positive bundleSort)
    (legString_wire (M := M) C positive T)
  have hu := unitIns_bundle_realisable M xfer roots hLs
  have h := (((hLT.tensor hu).comp (concatsRealisable_kinds M xfer roots conj keep bundleSort positive T
    [false, true])).comp hF).comp (hu.adjoint C conj keep)
  have h' := (h.reindex_in ((Equiv.refl (G × strType q T)).prodCongr (doubledLegEquiv q))).reindex_out
    (doubledLegEquiv q)
  rw [tensor_reindex_right] at h'
  refine h'.of_eq ?_
  unfold pairRead
  simp only [Matrix.mul_assoc]
  rfl

/-- **The string action read on a realisation is `pairRead` after the realisation**: if
`υ(o)(l, i) = Σ_g (F ε (ρ ⊗ (𝟙 ⊗ ·)))((g, o), (l, i))`, then `υ = pairRead F (ρ ⊗ 1)`. -/
theorem act_eq_pairRead {L : Type} [Fintype L] [DecidableEq L] (T : List Bool)
    (F : Matrix (G × strType q [false, true]) (G × strType q (T ++ [false, true])) ℂ)
    (ρ : Matrix (G × strType q T) L ℂ) (υ : Matrix (Fin q × Fin q) (L × (Fin q × Fin q)) ℂ)
    (h : ∀ o l i, υ o (l, i) = ∑ g, (F * strConcat (shoreKindCharts M) bundleSort T [false, true] *
      (ρ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))) (g, doubledLegEquiv q o)
        (l, doubledLegEquiv q i)) :
    υ = pairRead M T F * (ρ ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) := by
  have h1 : (ρ ⊗ₖ (1 : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ)) =
      (ρ ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)).submatrix
        ((Equiv.refl (G × strType q T)).prodCongr (doubledLegEquiv q))
        ((Equiv.refl L).prodCongr (doubledLegEquiv q)) := by
    ext ⟨a, o⟩ ⟨l, i⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have h2 : (unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))ᴴ * F *
      strConcat (shoreKindCharts M) bundleSort T [false, true] *
      ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ
        unitIns (F := shoreFamily M) bundleSort (strType q [false, true])) *
      (ρ ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) =
      (unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))ᴴ *
        (F * strConcat (shoreKindCharts M) bundleSort T [false, true] *
          (ρ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))) := by
    rw [Matrix.mul_assoc _ ((1 : Matrix (G × strType q T) (G × strType q T) ℂ) ⊗ₖ _), ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [h1, pairRead, Matrix.submatrix_mul_equiv, h2]
  ext o ⟨l, i⟩
  rw [h, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (doubledLegEquiv q o)]
  · simp [unitIns, Matrix.conjTranspose_apply]
  · intro s _ hs
    simp only [unitIns, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [if_neg hs, star_zero, zero_mul]
  · simp

end Doubled

section Actual

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) bundleSort

/-- **The adjoint coaction of an action of the bundle of `J` or `J′` read on its realisation by a realisable string
map is a nonzero multiple of a member** at the chart of the doubled wire and the normalized chart of the bundle. -/
theorem pairAct_adj_mem_of_string (hpc : IsPlace M bundleSort pc) (b : Bool)
    {υ : Matrix (Fin q × Fin q) ((pairLoopsBundle M xfer roots conj keep positive d hpc b).L × (Fin q × Fin q)) ℂ}
    {F₀ : Matrix (G × strType q [false, true])
      (G × strType q (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (pairRealStr M xfer roots conj keep positive d hpc b ++
      [false, true]) [false, true] F₀) {s : ℂ} (hs : s ≠ 0)
    (h : ∀ o l i, υ o (l, i) = ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
      (pairRealStr M xfer roots conj keep positive d hpc b) [false, true] *
      (pairReal M xfer roots conj keep positive d hpc b ⊗ₖ
        unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))) (g, doubledLegEquiv q o)
        (l, doubledLegEquiv q i)) :
    ∃ k : ℂ, k ≠ 0 ∧ k • (fun (cy : (pairLoopsBundle M xfer roots conj keep positive d hpc b).L × (Fin q × Fin q)) y =>
        (placeSlice υ cy.1)ᴴ cy.2 y : Matrix _ (Fin q × Fin q) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (doubledAmb M))
        (Fin.append (shores (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)))
          (shores (doubledAmb M))) (currents (doubledAmb M))
        (Fin.append (currents (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)))
          (currents (doubledAmb M))) (doubledAmbChart M)
        (orderedProductChart (bundleChartA M (pairLoopsBundle M xfer roots conj keep positive d hpc b))
          (doubledAmbChart M)) := by
  have hυ := act_eq_pairRead M _ _ _ _ h
  rw [pairRead_smul, Matrix.smul_mul] at hυ
  exact bundleAdjAct_mem_of_factor M (pairLoopsBundle M xfer roots conj keep positive d hpc b) (doubledWC M)
    (doubledWC_wire M positive (C := C)) (doubledAmb_fits M) _
    (pairRead_realisable M xfer roots conj keep positive _ hF₀) hs hυ

/-- **The Gram of the slices of such an action has finitely many power rays** (Section 13, the powers rule). -/
theorem pairAct_finitePowerRays_of_string (hpc : IsPlace M bundleSort pc) (b : Bool)
    {υ : Matrix (Fin q × Fin q) ((pairLoopsBundle M xfer roots conj keep positive d hpc b).L × (Fin q × Fin q)) ℂ}
    {F₀ : Matrix (G × strType q [false, true])
      (G × strType q (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])) ℂ}
    (hF₀ : (shoreKindCharts M).Realisable bundleSort (pairRealStr M xfer roots conj keep positive d hpc b ++
      [false, true]) [false, true] F₀) {s : ℂ} (hs : s ≠ 0)
    (h : ∀ o l i, υ o (l, i) = ∑ g, ((s • F₀) * strConcat (shoreKindCharts M) bundleSort
      (pairRealStr M xfer roots conj keep positive d hpc b) [false, true] *
      (pairReal M xfer roots conj keep positive d hpc b ⊗ₖ
        unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))) (g, doubledLegEquiv q o)
        (l, doubledLegEquiv q i)) :
    FinitePowerRays (famGram (placeSlice υ)) := by
  obtain ⟨k, hk, hN⟩ := pairAct_adj_mem_of_string M xfer roots conj keep positive d hpc b hF₀ hs h
  exact famGram_finitePowerRays_of_adjMem C finite conj keep
    (bundleChartA_iso M (pairLoopsBundle M xfer roots conj keep positive d hpc b)) (doubledAmbChart_iso M) υ hk hN

/-- The scale `(c^{1/2} ν)⁻¹` of the action between strings of legs is nonzero. -/
theorem pairActString_scale_ne (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ((((Real.sqrt (pairLoopsScale M xfer roots conj keep positive d hpc b) : ℝ) : ℂ)) *
      ((placeScale pair (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word : ℝ) : ℂ))⁻¹ ≠ 0 :=
  inv_ne_zero (mul_ne_zero (pairLoopsScale_sqrt_ne M xfer roots conj keep positive d hpc b)
    (by exact_mod_cast (placeScale_field M (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word).1))


include xfer roots conj keep positive in
/-- **Lemma 15.17 (a) at the bundles, the slices of `υ_J` are realisable** (Lemma 15.68): a nonzero multiple of the
adjoint coaction `(l, y) ↦ (υ_J)_l^*(y, ·)` of the action of the bundle of `J` (`b = true`) or `J′` (`b = false`) on
the doubled wire is a member, from the doubled wire to the bundle beside it, at the normalized chart of the bundle. -/
theorem bundlePairAct_slices_actual (hpc : IsPlace M bundleSort pc) (b : Bool) :
    ∃ k : ℂ, k ≠ 0 ∧ k • (fun (cy : (pairLoopsBundle M xfer roots conj keep positive d hpc b).L × (Fin q × Fin q)) y =>
        (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b) cy.1)ᴴ cy.2 y : Matrix _ (Fin q × Fin q) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (doubledAmb M))
        (Fin.append (shores (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)))
          (shores (doubledAmb M))) (currents (doubledAmb M))
        (Fin.append (currents (bundleAmb M (wordLen (pairLoopsBundle M xfer roots conj keep positive d hpc b).X.word)))
          (currents (doubledAmb M))) (doubledAmbChart M)
        (orderedProductChart (bundleChartA M (pairLoopsBundle M xfer roots conj keep positive d hpc b))
          (doubledAmbChart M)) :=
  pairAct_adj_mem_of_string M xfer roots conj keep positive d hpc b
    (pairActStringZ_realisable M xfer roots conj keep positive d hpc b)
    (pairActString_scale_ne M xfer roots conj keep positive d hpc b)
    (fun o l i => bundlePairAct_eq_pairActString M xfer roots conj keep positive d hpc b o i l)

include xfer roots conj keep positive in
/-- **The Gram of the slices of `υ_J` has finitely many power rays** (Lemma 15.68, Section 13, the powers rule), at
finite raw type: the input of the powers rule for the Gram of the slices. -/
theorem bundlePairAct_finitePowerRays (hpc : IsPlace M bundleSort pc) (b : Bool) :
    FinitePowerRays (famGram (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b))) :=
  pairAct_finitePowerRays_of_string M xfer roots conj keep positive d hpc b
    (pairActStringZ_realisable M xfer roots conj keep positive d hpc b)
    (pairActString_scale_ne M xfer roots conj keep positive d hpc b)
    (fun o l i => bundlePairAct_eq_pairActString M xfer roots conj keep positive d hpc b o i l)

end Actual

end SymPlGH.Paper.Section15Steps
