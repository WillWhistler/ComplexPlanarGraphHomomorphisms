module

public import SymPlGH.Paper.Section15BundlesLabelsActNaturalFirst
public import SymPlGH.Paper.Section15BundlesLabelsActNaturalYB
public import SymPlGH.Paper.Section15BundlesLabelsActNaturalAppend
public import SymPlGH.Paper.Section15BundlesLabelsActStringRead
public import SymPlGH.Paper.Section15BundlesLabelsActStringSecond
public import SymPlGH.Evaluation.Odd.Codes.PassReaderRead
public import SymPlGH.Paper.Section15BundlesJointFamily

/-!
# Lemma 15.68: the action of the labels on the doubled wire commutes with the passages of the bundles

Lemma 15.68 ((5d) the labels act on the doubled wire), Lemmas 15.43 ((L1), (L5)), 15.56, 15.57.

For every bundle `X̲` of the family of Lemma 15.67(a), the action `υ_J` of the bundle of `J` (or `J′`) on the doubled
wire `Vᵛ V` is natural for the passages of `X̲`: through `Vᵛ V` (`R̲_{X,Vᵛ V}`) and through the bundle of `J`
(`R̲_{X,J}`). The action is the map of strings `f` of Lemma 15.68 read on the realisation `z = c ρ_J` of the bundle of
`J`; the passage `R̲_{X,J}` is read through `z` as the passage of `X̲` through the realised string and the further list
(`bundleCross_compress`); `f`, read at the second numbers of `𝒪 ⊗ 𝒪'`, is respected by the lift of `X` at the first
numbers (the anchor rule (L5) over the lists of the family), hence its adjoint is natural for the passages read on the
bundle (`bundlePass_adj_free_of_anchor`); and the passage of the further list through `Vᵛ V` beside the realised string
is natural by (L1) and the Yang–Baxter relation of the coarse codes with the bundle and the string.

* `bundlePairAct_natural_of`: the naturality from the action read on the realisation and the anchor rule;
* `bundlePairAct_natural`: **Lemma 15.68, the action `υ_J` commutes with the passages of every bundle**;
* `partC_bundlePairAct_natural`: the same for the bundles of the family of Lemma 15.67(a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid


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

/-- **The passage of the further list through `Vᵛ V` beside the realised string is natural for the passages of a
bundle** (by (L1) and the Yang–Baxter relation of the coarse codes with the bundle and the string). -/
theorem besideOf_bundle_natural {hpc : IsPlace M bundleSort pc}
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (T₁ T₂ : List Bool) (a c : B.L) :
    passageBlock (bundleCompressH M xfer roots conj keep positive d B (T₁ ++ T₂)) a c *
        (besideOf ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₂) bundleSort)).submatrix
          (fun p => (strAppendEquiv T₁ T₂ p.1, p.2)) id =
      (besideOf ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₂) bundleSort)).submatrix
          (fun p => (strAppendEquiv T₁ T₂ p.1, p.2)) id *
        passageBlock (throughTwo (bundleCompressH M xfer roots conj keep positive d B T₁)
          (bundlePassB M xfer roots conj keep positive d B T₂)) a c := by
  set E : strType q (T₁ ++ T₂) × (shoreFamily M).Tup bundleSort ≃ (strType q T₁ × strType q T₂) ×
      (shoreFamily M).Tup bundleSort := (strAppendEquiv T₁ T₂).prodCongr (Equiv.refl _) with hE
  have hYB := blocks_of_intertwine _ _ _ (bundlePass_tau_yb M xfer roots conj keep positive d B T₂)
  simp only [passageBlock_throughTwo] at hYB
  have hN := besideOf_natural (S := strType q T₁) (bundlePassB M xfer roots conj keep positive d B T₁)
    (bundlePassB M xfer roots conj keep positive d B T₂) (bundleTauPair M xfer roots conj keep positive d B)ᴴ
    ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₂) bundleSort) hYB a c
  have hL : passageBlock (bundleCompressH M xfer roots conj keep positive d B (T₁ ++ T₂)) a c =
      (passageBlock (throughTwo (throughTwo (bundlePassB M xfer roots conj keep positive d B T₁)
        (bundlePassB M xfer roots conj keep positive d B T₂)) (bundleTauPair M xfer roots conj keep positive d B)ᴴ)
        a c).submatrix E E := by
    rw [bundleCompressH_eq, passageBlock_throughTwo, passageBlock_throughTwo]
    simp only [passageBlock_bundlePassB_append, kron_submatrix_left]
    ext p r
    simp only [Matrix.sum_apply, Matrix.submatrix_apply]
    rfl
  have hR : (besideOf ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₂) bundleSort)).submatrix
      (fun p => (strAppendEquiv T₁ T₂ p.1, p.2)) id =
      (besideOf ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier T₂) bundleSort)).submatrix E
        (Equiv.refl _) := rfl
  rw [hL, hR, Matrix.submatrix_mul_equiv, hN, ← bundleCompressH_eq]
  ext p r
  simp [Matrix.mul_apply]

set_option maxHeartbeats 1600000 in
/-- **The action `υ_J` commutes with the passages of a bundle, from the action read on the realisation** (Lemma 15.68):
if the bundle action is `(𝟙^* ⊗ 1) f ε (ρ_J ⊗ (𝟙 ⊗ ·))` for the map of strings `f` of Lemma 15.68, then `υ_J` is natural
for the passage `R̲_{X,Vᵛ V}` and the line `R̲_{X,J}`. -/
theorem bundlePairAct_natural_of (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (b : Bool)
    (hB3 : ∀ (o i : Fin q × Fin q) (l : (pairLoopsBundle M xfer roots conj keep positive d hpc b).L),
      bundlePairAct M xfer roots conj keep positive d hpc b o (l, i) =
        ∑ g, (pairActString M xfer roots conj keep positive d hpc b *
          strConcat (shoreKindCharts M) bundleSort (pairRealStr M xfer roots conj keep positive d hpc b) [false, true] *
          (pairReal M xfer roots conj keep positive d hpc b ⊗ₖ
            unitIns (F := shoreFamily M) bundleSort (strType q [false, true])))
          (g, doubledLegEquiv q o) (l, doubledLegEquiv q i))
    (hanch : anchorRule B.first [false, true] (pairRealStr M xfer roots conj keep positive d hpc b ++ [false, true])
      (pairActStringSecond M xfer roots conj keep positive d hpc b)ᴴ) :
    PassReaderNatural (bundlePassB M xfer roots conj keep positive d B [false, true])
      (bundleCross M xfer roots conj keep positive d B (pairLoopsBundle M xfer roots conj keep positive d hpc b))
      (placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b)) := by
  set Sr := pairRealStr M xfer roots conj keep positive d hpc b with hSr
  set f := pairActString M xfer roots conj keep positive d hpc b with hf
  set e := doubledLegEquiv q with he
  set cT := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (Sr ++ [false, true])) bundleSort with hcT
  set cS := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier Sr) bundleSort with hcS
  set ζ := cT * strConcat (shoreKindCharts M) bundleSort Sr [false, true] *
    (cSᴴ ⊗ₖ unitIns (F := shoreFamily M) bundleSort (strType q [false, true])) with hζ
  set φ := (stringsFreeCol M f)ᴴ * ζ with hφ
  set υs : Matrix (strType q [false, true])
      ((pairLoopsBundle M xfer roots conj keep positive d hpc b).L × strType q [false, true]) ℂ :=
    bundlePairActStr M xfer roots conj keep positive d hpc b with hυs
  have hF := bundleCross_compress M xfer roots conj keep positive d B
    (pairLoopsBundle M xfer roots conj keep positive d hpc b) lxfer
  have hfr := pairActStringSecond_adj_adjRight M xfer roots conj keep positive d hpc b
  -- the action read through `z = c ρ`
  have hυ : υs = φ * (bundleRealPass M xfer roots conj keep positive d
      (pairLoopsBundle M xfer roots conj keep positive d hpc b) ⊗ₖ (1 : Matrix (strType q [false, true])
        (strType q [false, true]) ℂ)) := by
    have hcSu : cSᴴ * cS = 1 := strFramePassage_unitary (shoreKindCharts M) bundleSort Sr
    have hcTu : cTᴴ * cT = 1 := strFramePassage_unitary (shoreKindCharts M) bundleSort (Sr ++ [false, true])
    have e1 : φ * (bundleRealPass M xfer roots conj keep positive d
        (pairLoopsBundle M xfer roots conj keep positive d hpc b) ⊗ₖ (1 : Matrix (strType q [false, true])
          (strType q [false, true]) ℂ)) =
        (unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))ᴴ * (f *
          strConcat (shoreKindCharts M) bundleSort Sr [false, true] *
          (pairReal M xfer roots conj keep positive d hpc b ⊗ₖ
            unitIns (F := shoreFamily M) bundleSort (strType q [false, true]))) := by
      rw [hφ, hζ, stringsFreeCol, bundleRealPass]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc cSᴴ, hcSu, Matrix.one_mul,
        ← Matrix.mul_assoc cTᴴ, hcTu, Matrix.one_mul]
    rw [e1]
    ext y ⟨l, y'⟩
    rw [hυs, bundlePairActStr, Matrix.submatrix_apply, Prod.map_apply, id, hB3]
    conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, unitIns, Matrix.of_apply, star_ite, star_one, star_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.apply_symm_apply, id]
    rfl
  -- the naturality of `φ = Φ^* ζ`
  have hN : ∀ a c, passageBlock (bundlePassB M xfer roots conj keep positive d B [false, true]) a c * φ =
      φ * passageBlock (throughTwo (bundleCompressH M xfer roots conj keep positive d B Sr)
        (bundlePassB M xfer roots conj keep positive d B [false, true])) a c := by
    intro a c
    have h1 := blocks_of_intertwine _ _ _
      (bundlePass_adj_free_of_anchor M xfer roots conj keep positive d B lxfer f hanch hfr) a c
    have hz : ζ = (besideOf ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false, true])
        bundleSort)).submatrix (fun p => (strAppendEquiv Sr [false, true] p.1, p.2)) id :=
      framePassage_concat_besideOf Sr [false, true]
    have h2 := besideOf_bundle_natural M xfer roots conj keep positive d B Sr [false, true] a c
    rw [hφ, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, hz, h2, ← Matrix.mul_assoc]
  have hPR := passReaderNatural_of_compress_blocks (bundlePassB M xfer roots conj keep positive d B [false, true])
    (bundleCross M xfer roots conj keep positive d B (pairLoopsBundle M xfer roots conj keep positive d hpc b))
    (bundleRealPass M xfer roots conj keep positive d (pairLoopsBundle M xfer roots conj keep positive d hpc b))
    (bundleCompressH M xfer roots conj keep positive d B Sr) φ υs hF hυ hN
  exact hPR

/-- **`υ_J` on the doubled wire `Fin q × Fin q`** from its form on the string of legs `Vᵛ V`. -/
theorem passReaderNatural_doubledLeg {U Z : Type} [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
    {pass : Matrix (strType q [false, true] × U) (U × strType q [false, true]) ℂ} {line : Matrix (Z × U) (U × Z) ℂ}
    {υ : Matrix (Fin q × Fin q) (Z × (Fin q × Fin q)) ℂ}
    (h : PassReaderNatural pass line (placeSlice (υ.submatrix (doubledLegEquiv q).symm
      (Prod.map id (doubledLegEquiv q).symm)))) :
    PassReaderNatural (reindexCarrierPassage (doubledLegEquiv q) pass) line (placeSlice υ) := by
  have hR := PassReaderNatural.reindex_letter h (doubledLegEquiv q)
  have hfun : (fun x => (placeSlice (υ.submatrix (doubledLegEquiv q).symm
      (Prod.map id (doubledLegEquiv q).symm)) x).submatrix (doubledLegEquiv q) (doubledLegEquiv q)) =
      placeSlice υ := by
    funext x
    ext y y'
    rfl
  rw [hfun] at hR
  exact hR

/-- **Lemma 15.68, the action `υ_J` commutes with the passages of every bundle**, on the string of legs `Vᵛ V`: for
every bundle `X̲`, `υ_J` is natural for `R̲_{X,Vᵛ V}` and the line `R̲_{X,J}`. -/
theorem bundlePairAct_natural_legs (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (b : Bool) :
    PassReaderNatural (bundlePassB M xfer roots conj keep positive d B [false, true])
      (bundleCross M xfer roots conj keep positive d B (pairLoopsBundle M xfer roots conj keep positive d hpc b))
      (placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b)) :=
  bundlePairAct_natural_of M xfer roots conj keep positive d hpc lxfer B b
    (bundlePairAct_eq_pairActString M xfer roots conj keep positive d hpc b)
    (pairActStringSecond_anchorRule M xfer roots conj keep positive d hpc b lxfer B).2

/-- **Lemma 15.68, the action `υ_J` commutes with the passages of every bundle**, on the doubled wire
`Fin q × Fin q`. -/
theorem bundlePairAct_natural (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) (b : Bool) :
    PassReaderNatural
      (reindexCarrierPassage (doubledLegEquiv q) (bundlePassB M xfer roots conj keep positive d B [false, true]))
      (bundleCross M xfer roots conj keep positive d B (pairLoopsBundle M xfer roots conj keep positive d hpc b))
      (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b)) := by
  have h := bundlePairAct_natural_legs M xfer roots conj keep positive d hpc lxfer B b
  rw [bundlePairActStr] at h
  exact passReaderNatural_doubledLeg h

/-- **Lemma 15.68 for the family of Lemma 15.67(a)**: `υ_J` commutes with the passages of the label wires of the
grades, the centre, `J` and `J′`. -/
theorem partC_bundlePairAct_natural (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    (t : PartCIndex) (b : Bool) :
    PassReaderNatural
      (reindexCarrierPassage (doubledLegEquiv q)
        (bundlePassB M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc t).B
          [false, true]))
      (bundleCross M xfer roots conj keep positive d (partCFamily M xfer roots conj keep positive d hpc t).B
        (pairLoopsBundle M xfer roots conj keep positive d hpc b))
      (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc b)) :=
  bundlePairAct_natural M xfer roots conj keep positive d hpc lxfer _ b

/-- **Lemma 15.68 on the carrier `Vᵛ V` of the joint family** (Lemma 15.67): `υ_J` commutes with the passage of every
bundle `t` of the family through the carrier and with the line `R̲_{t,J}`. -/
theorem bundlePairAct_natural_jointLeg (hpc : IsPlace M bundleSort pc) (lxfer : LocalToFine D period M.X hl hr)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ι → BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (t : ι) (b : Bool) :
    PassReaderNatural ((jointLegCarrier lxfer W [false, true]).pass (Sum.inr t))
      (bundleCross M xfer roots conj keep positive d (W t).B (pairLoopsBundle M xfer roots conj keep positive d hpc b))
      (placeSlice (bundlePairActStr M xfer roots conj keep positive d hpc b)) :=
  bundlePairAct_natural_legs M xfer roots conj keep positive d hpc lxfer (W t).B b

end SymPlGH.Paper.Section15Steps
