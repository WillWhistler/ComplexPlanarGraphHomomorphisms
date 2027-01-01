module

public import SymPlGH.Paper.Section15EqualLabelsPrintedCross
public import SymPlGH.Paper.Section15StepsBundlesEqualLabelsLemma
public import SymPlGH.Paper.Section15HostCarrierProduct
public import SymPlGH.Paper.Section15StepsBundlesBraidSymmetry
public import SymPlGH.Paper.Section15StepsLiftsTraces

/-!
# Lemma 15.58 (vi): `α ↦ α · u̲` commutes with the passages through the bundles and the coarse label wires

* `unitBundle_cross_lift`: the lift `u_∅ : 𝒪 → X̲_∅` of the unit of the unit object carries the passage `τ_Z` of the
  coarse numbers through a bundle `Z̲` to the passage of the unit bundle through `Z̲`,
  `R̲_{∅,Z} (u_∅(α) ⊗ y) = (1 ⊗ u_∅)(τ_Z (α ⊗ y))`;
* `bundleUnitMap_cross`: for `a = f̲ u_∅`, `R̲_{X,Z} (a(α) ⊗ y) = (1 ⊗ a)(τ_Z (α ⊗ y))`;
* `bundleUnitMap_codePass`: for `a = f̲ u_∅` and a coarse label wire `𝒞_b`,
  `c_b (a(α) ⊗ y) = (1 ⊗ a)(c_{𝒪,b} (α ⊗ y))`, `c_{𝒪,b}` the passage of the coarse numbers through `𝒞_b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.Section15 (tupCarrier)
open scoped Matrix Kronecker ComplexOrder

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
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The passage of the coarse numbers through the tuples is an involution**: `c_{𝒪,𝒪}² = 1`. -/
theorem tupPass_sq :
    (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) bundleSort *
      (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) bundleSort = 1 := by
  have hs := framePassage_tupCarrier_symm (F := shoreFamily M) bundleSort bundleSort
  nth_rewrite 2 [hs]
  exact framePassage_mul_adj _

/-- **`z = c ρ_Z` carries the passage `τ_Z` of the coarse numbers through `Z̲`** to their passage through the string
`T_Z` and then through the tuples. -/
theorem bundleRealPass_tau (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (α : (shoreFamily M).Tup bundleSort → ℂ) (y : Z.L → ℂ)
    (t : strType q (realPow (wordLen Z.X.word))) :
    (fun r : (shoreFamily M).Tup bundleSort × (shoreFamily M).Tup bundleSort =>
        ((bundleRealPass M xfer roots conj keep positive d Z ⊗ₖ
            (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) *ᵥ
          (bundleTauPair M xfer roots conj keep positive d Z *ᵥ fun r' => α r'.1 * y r'.2)) ((t, r.1), r.2)) =
      (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) bundleSort *ᵥ
        fun r => ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (realPow (wordLen Z.X.word)))
            bundleSort *ᵥ fun r' => α r'.1 * (bundleRealPass M xfer roots conj keep positive d Z *ᵥ y) (r'.2, r.2))
          (t, r.1) := by
  set z := bundleRealPass M xfer roots conj keep positive d Z with hz
  have hρ := liftReal_hom M xfer roots conj keep positive d bundleSort hpc Z.X Z.i Z.hi Z.hii
  have hF := SymPlGH.Paper.Section15.framePassage_hom (shoreFamily M) bundleSort
    ((shoreKindCharts M).strCarrier (realPow (wordLen Z.X.word)))
  have hzH := hρ.comp hF
  have hnat := framePassage_natural_of_hom hzH bundleSort
  have hτZ := bundleTau_eq_framePassage M xfer roots conj keep positive d Z (Pt := 1) bundleSort
  have k : (z ⊗ₖ (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ)) *ᵥ
      (bundleTauPair M xfer roots conj keep positive d Z *ᵥ fun r' => α r'.1 * y r'.2) =
      (shoreFamily M).framePassage (((shoreKindCharts M).strCarrier (realPow (wordLen Z.X.word))).tensor (tupCarrier (shoreFamily M) bundleSort))
        bundleSort *ᵥ fun r => α r.1 * (z *ᵥ y) r.2 := by
    rw [Matrix.mulVec_mulVec, show bundleTauPair M xfer roots conj keep positive d Z = _ from hτZ, hnat,
      ← Matrix.mulVec_mulVec, kron_mulVec_prod, Matrix.one_mulVec]
  rw [k]
  funext ⟨o', A⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, framePassage_tensor_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine (sum5_permE fun a b c e h =>
    (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier (realPow (wordLen Z.X.word))) bundleSort
        (t, h) (a, b) * (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) bundleSort (o', A) (h, c) *
      (α a * (z (b, c) e * y e))).trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The lift of the unit of the unit object carries the passage of the coarse numbers through a bundle to the
passage of the unit bundle through it**: `R̲_{∅,Z} (u_∅(α) ⊗ y) = (1 ⊗ u_∅)(τ_Z (α ⊗ y))`. -/
theorem unitBundle_cross_lift (lxfer : LocalToFine D period M.X hl hr)
    (Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive) (d := d) hpc) (α : (shoreFamily M).Tup bundleSort → ℂ) (y : Z.L → ℂ) :
    bundleCross M xfer roots conj keep positive d (unitBundle M xfer roots conj keep positive d hpc) Z *ᵥ
        (fun q => (unitBundleLift M xfer roots conj keep positive d hpc *ᵥ α) q.1 * y q.2) =
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ
        (bundleTauPair M xfer roots conj keep positive d Z *ᵥ fun q => α q.1 * y q.2) := by
  set B0 := unitBundle M xfer roots conj keep positive d hpc with hB0
  have hbZ := (longer_baseRealisation M xfer roots conj keep positive d bundleSort hpc Z.X Z.i Z.hi Z.hii).1
  have hτu := longer_tau_unitary M xfer roots conj keep positive d bundleSort bundleSort
    ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B0.X B0.hk B0.i B0.hi B0.hii
  have hz := unitary_mul_gram ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier
      (realPow (wordLen Z.X.word))) bundleSort) (bundleReal M xfer roots conj keep positive d hpc Z.X Z.i Z.hi Z.hii)
    (framePassage_adj_mul _) hbZ.2.1
  have hu' := (unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec
  exact cross_map_of_compress _ _ _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hbZ.1.ne') hz hτu.2
    (bundleCross_compress_tau M xfer roots conj keep positive d B0 Z lxfer)
    (bundlePass_liftedVector M xfer roots conj keep positive d B0 (unitBundleLift M xfer roots conj keep positive d hpc)
      hu' (realPow (wordLen Z.X.word)))
    (unitLift_tau M xfer roots conj keep positive d hpc lxfer)
    (fun α y t => bundleRealPass_tau M xfer roots conj keep positive d hpc Z α y t) (tupPass_sq M) α y

/-- **Lemma 15.58 (vi), `α ↦ α · u̲` commutes with the passages through the bundles**: for a unit `u` in `𝔉₀` with
lift `f̲` and `a = f̲ u_∅`, `R̲_{X,Z} (a(α) ⊗ y) = (1 ⊗ a)(τ_Z (α ⊗ y))`, `τ_Z` the passage of the coarse numbers
through `Z̲`. -/
theorem bundleUnitMap_cross (lxfer : LocalToFine D period M.X hl hr)
    (B Z : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {f : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hf : ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • f))
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base f fl)
    (α : (shoreFamily M).Tup bundleSort → ℂ) (y : Z.L → ℂ) :
    bundleCross M xfer roots conj keep positive d B Z *ᵥ
        (fun q => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) q.1 * y q.2) =
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
        (bundleTauPair M xfer roots conj keep positive d Z *ᵥ fun q => α q.1 * y q.2) := by
  obtain ⟨c, hc, hcf⟩ := hf
  have hBL := bundles_lemma M xfer roots conj keep positive d hpc lxfer
  have k := hBL.2.2.1 (unitBundle M xfer roots conj keep positive d hpc) Z B hcf (c • fl) (hfl.smul' M c)
  rw [Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul] at k
  have hn : bundleCross M xfer roots conj keep positive d B Z * (fl ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) =
      ((1 : Matrix Z.L Z.L ℂ) ⊗ₖ fl) *
        bundleCross M xfer roots conj keep positive d (unitBundle M xfer roots conj keep positive d hpc) Z :=
    smul_right_injective _ hc k
  set u0 := unitBundleLift M xfer roots conj keep positive d hpc with hu0
  have e1 : (fun q : B.L × Z.L => ((fl * u0) *ᵥ α) q.1 * y q.2) =
      (fl ⊗ₖ (1 : Matrix Z.L Z.L ℂ)) *ᵥ fun q => (u0 *ᵥ α) q.1 * y q.2 := by
    rw [kron_mulVec_prod, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  rw [e1, Matrix.mulVec_mulVec, hn, ← Matrix.mulVec_mulVec,
    unitBundle_cross_lift M xfer roots conj keep positive d hpc lxfer Z α y, Matrix.mulVec_mulVec,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- **Lemma 15.58 (vi), `α ↦ α · u̲` commutes with the passages through the coarse label wires**: for `a = f̲ u_∅`
and the passage `c_b = τ_b^*` of the bundle through the coarse label wire `𝒞_b`,
`c_b (a(α) ⊗ y) = (1 ⊗ a)(c_{𝒪,b} (α ⊗ y))`, `c_{𝒪,b}` the passage of the coarse numbers through `𝒞_b`. -/
theorem bundleUnitMap_codePass (lxfer : LocalToFine D period M.X hl hr)
    (B : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep) (positive := positive)
      (d := d) hpc) {u : Matrix B.X.Xo (unitBundle M xfer roots conj keep positive d hpc).X.Xo ℂ}
    (hu : ∃ c : ℂ, c ≠ 0 ∧ F0Map (unitBundle M xfer roots conj keep positive d hpc).X B.X (c • u))
    (fl : Matrix B.L (unitBundle M xfer roots conj keep positive d hpc).L ℂ)
    (hfl : IsLiftOf (unitBundle M xfer roots conj keep positive d hpc).base B.base u fl) (b : Bool)
    (α : (shoreFamily M).Tup bundleSort → ℂ) (y : (shoreFamily M).Tup ![b] → ℂ) :
    bundleCodePass M xfer roots conj keep positive d hpc B b *ᵥ
        (fun p => ((fl * unitBundleLift M xfer roots conj keep positive d hpc) *ᵥ α) p.1 * y p.2) =
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ
          (fl * unitBundleLift M xfer roots conj keep positive d hpc)) *ᵥ
        ((shoreFamily M).framePassage (tupCarrier (shoreFamily M) ![b]) bundleSort *ᵥ fun p => α p.1 * y p.2) := by
  set u0 := unitBundleLift M xfer roots conj keep positive d hpc with hu0
  set τB := bundleTau M xfer roots conj keep positive d hpc B.X B.i b with hτB
  set F := (shoreFamily M).framePassage (tupCarrier (shoreFamily M) bundleSort) ![b] with hF
  have hB : τB * τBᴴ = 1 ∧ τBᴴ * τB = 1 :=
    longer_tau_unitary M xfer roots conj keep positive d bundleSort ![b]
      ((pair.rightSupport.card : ℝ) * pair.leftSupport.card * (q : ℝ)⁻¹) hpc B.X
      (GradeZeroRange.longer_keepsAll M xfer roots conj keep positive d bundleSort ![b] hpc B.X) B.i B.hi B.hii
  have hn := bundleTau_natural_smul M xfer roots conj keep positive d hpc hu fl hfl b
  have h0 : bundleTau M xfer roots conj keep positive d hpc (unitBundle M xfer roots conj keep positive d hpc).X
      (unitBundle M xfer roots conj keep positive d hpc).i b *
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ u0) = (u0 ⊗ₖ
        (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) * F := by
    have hτ := bundleTau_eq_framePassage M xfer roots conj keep positive d
      (unitBundle M xfer roots conj keep positive d hpc) (Pt := 0) ![b]
    exact (congrArg (fun Zm => Zm * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ u0))
      hτ).trans (framePassage_natural_of_hom (unitLift_hom M xfer roots conj keep positive d hpc lxfer) ![b]).symm
  have ha : τB * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) =
      ((fl * u0) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) * F := by
    rw [show ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) =
        ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ fl) *
          ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ u0) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
      ← Matrix.mul_assoc, hn, Matrix.mul_assoc, h0, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hFu : F * Fᴴ = 1 :=
    (CodeFamily.cablePass_unitary (fun i => (tupCarrier (shoreFamily M) bundleSort).pass (![b] i))
      fun i => (tupCarrier (shoreFamily M) bundleSort).magic _).1
  have key : τBᴴ * ((fl * u0) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) =
      ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) * Fᴴ := by
    calc τBᴴ * ((fl * u0) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ))
        = τBᴴ * ((fl * u0) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) * (F * Fᴴ) := by
          rw [hFu, Matrix.mul_one]
      _ = τBᴴ * (((fl * u0) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) * F) * Fᴴ := by
          simp only [Matrix.mul_assoc]
      _ = τBᴴ * τB * ((1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ) ⊗ₖ (fl * u0)) * Fᴴ := by
          rw [← ha]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB.2, Matrix.one_mul]
  have hsymm := framePassage_tupCarrier_symm (F := shoreFamily M) ![b] bundleSort
  have e1 : (fun p : B.L × (shoreFamily M).Tup ![b] => ((fl * u0) *ᵥ α) p.1 * y p.2) =
      ((fl * u0) ⊗ₖ (1 : Matrix ((shoreFamily M).Tup ![b]) ((shoreFamily M).Tup ![b]) ℂ)) *ᵥ
        fun p => α p.1 * y p.2 := by
    rw [kron_mulVec_prod, Matrix.one_mulVec]
  show τBᴴ *ᵥ _ = _
  rw [e1, Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec, hsymm]

end SymPlGH.Paper.Section15Steps
