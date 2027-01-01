module

public import SymPlGH.Paper.Section15CentreMarginalSlices
public import SymPlGH.Paper.Section15BundlesCodeHoms
public import SymPlGH.Paper.Section15BundlesLabelsActPlace
public import SymPlGH.Paper.Section15CentreInPairsLaws
public import SymPlGH.Paper.Section15BundlesFamilyAlgebraic
public import SymPlGH.Paper.Section15BundlesLabelsActActual
public import SymPlGH.Paper.Section15LiftedMapsRealisable
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedShore

/-!
# Lemma 15.69: the slices of the bundle of the centre are an action of its code (CA3)

The labels of the bundle of the centre act on the dual leg by the slices `ς_t` (`centreBundleSlices`). Through the
lift of the left insertion of the centre into `J` they are the slices of a dagger action of the code of the bundle
(Lemma 15.17(a), (CA5); (15.marginal)), so they are multiplicative for the bundled product, the bundled unit acts as
the identity, and the adjoint of a slice is the slice of the star (`centreBundleSlices_code`).

* `centreBundle_placeAction`: the action of the bundle of the centre through `J` is a dagger action of its code;
* `centreBundleSlices_code`: **(CA3) at the bundle**, `ς_t ς_t' = Σ_v m(v; t, t') ς_v`, `Σ_t η(t) ς_t = 1`,
  `ς_tᴴ = Σ_c cup(t, c) ς_c`;
* `bundlePairAct_algebraic`, `centreJLift_algebraic`: the slices of the action of `J` and the lift of the insertion of
  the centre have algebraic entries;
* `centreBundleSlices_algebraic`, `cellCentreSlices_algebraic`: the slices of the bundle of the centre and of the
  centre of the cell have algebraic entries.

Paper: Lemma 15.69; Lemma 15.17(a), (b) (Step 6, eq. (15.marginal)); (CA3), (CA5).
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
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- A matrix of the dual leg is determined by its reading on `Fin q`. -/
theorem dualLeg_submatrix_inj {q : ℕ} {X Y : Matrix (strType q [false]) (strType q [false]) ℂ}
    (h : X.submatrix (dualLegEquiv q).symm (dualLegEquiv q).symm =
      Y.submatrix (dualLegEquiv q).symm (dualLegEquiv q).symm) : X = Y := by
  ext i j
  have e := congrFun (congrFun h (dualLegEquiv q i)) (dualLegEquiv q j)
  simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using e


section Algebraic

local notation "𝔸" => algebraicClosure ℚ ℂ

theorem alg_star {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ (star z) := by
  rw [← mem_algebraicClosure_iff] at hz ⊢
  rw [mem_algebraicClosure_iff] at hz ⊢
  exact hz.algHom (Complex.conjAe.toAlgHom.restrictScalars ℚ)

theorem alg_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, IsAlgebraic ℚ (f i)) :
    IsAlgebraic ℚ (∑ i ∈ s, f i) := by
  rw [← mem_algebraicClosure_iff]
  exact sum_mem fun i hi => mem_algebraicClosure_iff.mpr (h i hi)

theorem alg_inv {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ z⁻¹ := by
  rw [← mem_algebraicClosure_iff] at hz ⊢
  exact inv_mem hz

end Algebraic

section Centre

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The bundle of the centre acts through `J` by a dagger action of its code** (Lemma 15.17(a), (CA5)): the action
`υ_J` of `J` on the doubled wire (Lemma 15.68) read through the lift of the left insertion of the centre. -/
theorem centreBundle_placeAction (lxfer : LocalToFine D period M.X hl hr) :
    (centreWithProduct M xfer roots conj keep positive d hpc).code.PlaceAction
      (actionThrough (K := (centreWithProduct M xfer roots conj keep positive d hpc).code)
        (K' := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code)
        (centreJLift M xfer roots conj keep positive d hpc)
        (bundlePairAct M xfer roots conj keep positive d hpc true)) :=
  bundleCode_placeAction_through (bundlePairAct_placeAction M xfer roots conj keep positive d lxfer hpc true)
    (centreJLift_isLift M xfer roots conj keep positive d hpc) centreLeftMap_mul centreLeftMap_unit
    centreLeftMap_frob

/-- **(CA3) at the bundle of the centre** (Lemma 15.69): the slices `ς_t` of the labels of the bundle of the centre on
the dual leg are multiplicative for the bundled product, `ς_t ς_t' = Σ_v m(v; t, t') ς_v`, the bundled unit acts as
the identity, `Σ_t η(t) ς_t = 1`, and the adjoint of a slice is the slice of the star, `ς_tᴴ = Σ_c cup(t, c) ς_c`. -/
theorem centreBundleSlices_code (lxfer : LocalToFine D period M.X hl hr) :
    (∀ t t' : (centreWithProduct M xfer roots conj keep positive d hpc).code.H,
      centreBundleSlices M xfer roots conj keep positive d hpc t *
          centreBundleSlices M xfer roots conj keep positive d hpc t' =
        ∑ v, (centreWithProduct M xfer roots conj keep positive d hpc).code.m v (t, t') •
          centreBundleSlices M xfer roots conj keep positive d hpc v) ∧
    (∑ t : (centreWithProduct M xfer roots conj keep positive d hpc).code.H,
      (centreWithProduct M xfer roots conj keep positive d hpc).code.η t () •
        centreBundleSlices M xfer roots conj keep positive d hpc t = 1) ∧
    (∀ t : (centreWithProduct M xfer roots conj keep positive d hpc).code.H,
      (centreBundleSlices M xfer roots conj keep positive d hpc t)ᴴ =
        ∑ c, (centreWithProduct M xfer roots conj keep positive d hpc).code.cup t c •
          centreBundleSlices M xfer roots conj keep positive d hpc c) := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hρ := centreBundle_placeAction M xfer roots conj keep positive d hpc lxfer
  have hs := centre_actionThrough_eq_slices M xfer roots conj keep positive d hpc
  set e := (dualLegEquiv q).symm with he
  set ς := centreBundleSlices M xfer roots conj keep positive d hpc with hς
  have hsum : ∀ (c : (centreWithProduct M xfer roots conj keep positive d hpc).code.H → ℂ),
      (∑ v, c v • ς v).submatrix e e ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ) =
        ∑ v, c v • ((ς v).submatrix e e ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
    intro c
    ext a b
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, mul_assoc]
  refine ⟨fun t t' => ?_, ?_, fun t => ?_⟩
  · have k := hρ.mul t t'
    simp only [hs] at k
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.submatrix_mul_equiv, ← hsum] at k
    exact dualLeg_submatrix_inj (SymPlGH.Evaluation.Odd.Codes.kron_one_cancel k)
  · have k := hρ.unit
    simp only [hs] at k
    rw [← hsum, ← Matrix.one_kronecker_one] at k
    refine dualLeg_submatrix_inj ((SymPlGH.Evaluation.Odd.Codes.kron_one_cancel k).trans ?_)
    ext a b
    simp [Matrix.one_apply]
  · have k := hρ.dagger t
    simp only [hs] at k
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_submatrix, ← hsum] at k
    exact dualLeg_submatrix_inj (SymPlGH.Evaluation.Odd.Codes.kron_one_cancel k)


/-- **The slices of the action of `J` on the doubled wire have algebraic entries** (Lemma 15.68): a nonzero multiple
of their adjoint coaction is a member at algebraic charts, and the unit law fixes the multiple. -/
theorem bundlePairAct_algebraic (lxfer : LocalToFine D period M.X hl hr) :
    ∀ l a b, IsAlgebraic ℚ (placeSlice (bundlePairAct M xfer roots conj keep positive d hpc true) l a b) := by
  obtain ⟨k, hk, hmem⟩ := bundlePairAct_slices_actual M xfer roots conj keep positive d hpc true
  have hA : ∀ z x, IsAlgebraic ℚ (doubledAmbChart M z x) :=
    WordChart.chartOn_algebraic (A := doubledWC M)
      (fun z x => legString_algebraic M [false, true] z ((doubledLegEquiv q) x)) _
  have hρJ := partC_real_algebraic M xfer roots conj keep positive d (hpc := hpc) (.inr (.inr true))
  have hB := orderedProductChart_algebraic
    (bundleChartA_algebraic M (B := pairLoopsBundle M xfer roots conj keep positive d hpc true) hρJ) hA
  have hX := bank_entries_algebraic _ (doubledAmbChart_iso M)
    (SymPlGH.TwoSorted.MarkedRectangularOperator.orderedProductChart_isometry _ _ (bundleChartA_iso M _) (doubledAmbChart_iso M)) hA hB hmem
  set υ := bundlePairAct M xfer roots conj keep positive d hpc true with hυ
  have h1 : ∀ l a b, IsAlgebraic ℚ (star k * placeSlice υ l a b) := by
    intro l a b
    have e := alg_star (hX (l, b) a)
    simpa [Matrix.smul_apply, Matrix.conjTranspose_apply, star_mul'] using e
  have hη := bundleUnit_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) lxfer (partCFamily M xfer roots conj keep positive d hpc (.inr (.inr true))) hρJ
    (bundleProduct_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) _ hρJ (partC_mul_F0_real M xfer roots conj keep positive d (.inr (.inr true))))
  have hU := (bundlePairAct_placeAction M xfer roots conj keep positive d lxfer hpc true).unit
  set c0 : Fin q × Fin q := (⟨0, positive⟩, ⟨0, positive⟩)
  have hks : IsAlgebraic ℚ (star k) := by
    have e := congrFun (congrFun hU c0) c0
    rw [Matrix.one_apply_eq, Matrix.sum_apply] at e
    have : star k = ∑ l, (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.η l () *
        (star k * placeSlice υ l c0 c0) := by
      calc star k = star k * 1 := (mul_one _).symm
        _ = _ := by
          rw [← e, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul]
          ring
    rw [this]
    exact alg_sum _ _ fun l _ => (hη l ()).mul (h1 l c0 c0)
  have hk' : star k ≠ 0 := star_ne_zero.mpr hk
  intro l a b
  have e : placeSlice υ l a b = (star k)⁻¹ * (star k * placeSlice υ l a b) := by
    rw [← mul_assoc, inv_mul_cancel₀ hk', one_mul]
  rw [e]
  exact (alg_inv hks).mul (h1 l a b)

/-- **The lift of the left insertion of the centre into `J` has algebraic entries**: read through the realisations of
the two bundles a nonzero multiple of it is realisable, and the unit law fixes the multiple. -/
theorem centreJLift_algebraic (lxfer : LocalToFine D period M.X hl hr) :
    ∀ l t, IsAlgebraic ℚ (centreJLift M xfer roots conj keep positive d hpc l t) := by
  obtain ⟨c, hc, hF⟩ := centreLeftMap_F0 (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) (hpc := hpc)
  have hfl := centreJLift_isLift M xfer roots conj keep positive d hpc
  have hre := liftedMap_realised_realisable M xfer roots conj keep d positive bundleSort hpc
    (centreWithProduct M xfer roots conj keep positive d hpc).B.X
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.X
    (centreWithProduct M xfer roots conj keep positive d hpc).B.base
    (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B.base hF
    (c • centreJLift M xfer roots conj keep positive d hpc) (hfl.smul' M c)
  have hread := WordChart.Realisable.algebraic hre (bundleWordChart_algebraic M _) (bundleWordChart_algebraic M _)
  have hρZ := partC_real_algebraic M xfer roots conj keep positive d (hpc := hpc) (.inr (.inl ()))
  have hρJ := partC_real_algebraic M xfer roots conj keep positive d (hpc := hpc) (.inr (.inr true))
  have hcf := alg_of_read
    (bundleData_scale_ne M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (centreWithProduct M xfer roots conj keep positive d hpc).B)
    (bundleData_scale_ne M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B)
    (bundleData_real_gram M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (centreWithProduct M xfer roots conj keep positive d hpc).B)
    (bundleData_real_gram M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).B)
    hρZ hρJ (placeScale_algebraic M _) (placeScale_algebraic M _) _ hread
  have hηZ := bundleUnit_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) lxfer (partCFamily M xfer roots conj keep positive d hpc (.inr (.inl ()))) hρZ
    (bundleProduct_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) _ hρZ (partC_mul_F0_real M xfer roots conj keep positive d (.inr (.inl ()))))
  have hηJ := bundleUnit_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) lxfer (partCFamily M xfer roots conj keep positive d hpc (.inr (.inr true))) hρJ
    (bundleProduct_algebraic M (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) _ hρJ (partC_mul_F0_real M xfer roots conj keep positive d (.inr (.inr true))))
  have hu := bundleCode_hom_unit hfl (centreLeftMap_unit (M := M) (xfer := xfer) (roots := roots) (conj := conj)
    (keep := keep) (positive := positive) (d := d) (hpc := hpc))
  intro l t
  set ηJ := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.η with hηJdef
  have hne : ∃ a, ηJ a () ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have h0 : ηJ = 0 := by ext a u; exact hall a
    have hlu := (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.frob.leftUnit
    have hz : insertLeftUnit ηJ = 0 := by
      rw [h0]; ext p x; simp [insertLeftUnit]
    rw [hz, Matrix.mul_zero] at hlu
    have := congrFun (congrFun hlu l) l
    rw [show (pairLoopsWithProduct M xfer roots conj keep positive d hpc true).code.P = 1 from rfl,
      Matrix.zero_apply, Matrix.one_apply_eq] at this
    exact zero_ne_one this
  obtain ⟨a, ha⟩ := hne
  have hca : c * ηJ a () = ∑ t', (c • centreJLift M xfer roots conj keep positive d hpc) a t' *
      (centreWithProduct M xfer roots conj keep positive d hpc).code.η t' () := by
    have e := congrFun (congrFun hu a) ()
    rw [Matrix.mul_apply] at e
    rw [← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  have hcalg : IsAlgebraic ℚ c := by
    have e : c = (c * ηJ a ()) * (ηJ a ())⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
    rw [e, hca]
    exact (alg_sum _ _ fun t' _ => (hcf a t').mul (hηZ t' ())).mul (alg_inv (hηJ a ()))
  have e : centreJLift M xfer roots conj keep positive d hpc l t =
      c⁻¹ * (c • centreJLift M xfer roots conj keep positive d hpc) l t := by
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [e]
  exact (alg_inv hcalg).mul (hcf l t)

/-- **The slices of the bundle of the centre have algebraic entries** (Lemma 15.69): by (15.marginal) they are the
combinations, through the lift of the left insertion of the centre, of the slices of the action of `J`. -/
theorem centreBundleSlices_algebraic (lxfer : LocalToFine D period M.X hl hr) :
    ∀ t a b, IsAlgebraic ℚ (centreBundleSlices M xfer roots conj keep positive d hpc t a b) := by
  intro t a b
  have hs := centre_actionThrough_eq_slices M xfer roots conj keep positive d hpc t
  rw [placeSlice_actionThrough] at hs
  have e := congrFun (congrFun hs (dualLegEquiv q a, ⟨0, positive⟩)) (dualLegEquiv q b, ⟨0, positive⟩)
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply_eq,
    mul_one, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at e
  rw [← e]
  exact alg_sum _ _ fun l _ => (centreJLift_algebraic M xfer roots conj keep positive d hpc lxfer l t).mul
    (bundlePairAct_algebraic M xfer roots conj keep positive d hpc lxfer l _ _)

end Centre

section Cell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The slices of the centre of the cell have algebraic entries** (Lemma 15.17(b)): the slices
`A_a = Σ_w ι_{wa} T_w` of the head action `T` of the centre at the scale `κ`, read through the isometry `ι` onto the
range of the code of the centre. -/
theorem cellCentreSlices_algebraic :
    ∀ (a : (RNatCell.zWordCode Y).codeR.H) i j, IsAlgebraic ℚ ((∑ w, (RNatCell.zWordCode Y).embR w a •
      RNatCell.centreTurnAct Y (RNatCell.centreKappa Y) (RNatCell.zWordCode Y).eOf w) i j) := by
  intro a i j
  rw [Matrix.sum_apply]
  exact alg_sum _ _ fun w _ => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact ((RNatCell.zWordCode Y).embR_algebraic w a).mul (RNatCell.centreTurnAct_algebraic Y w i j)

end Cell

end SymPlGH.Paper.Section15Steps
