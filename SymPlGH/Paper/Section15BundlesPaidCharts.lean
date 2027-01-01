module

public import SymPlGH.Paper.Section15BundlesAmbientWords
public import SymPlGH.Paper.Section15BundlesJointNumbering
public import SymPlGH.Paper.Section15StepsLiftsRealisationsRealisableStrings
public import SymPlGH.Evaluation.Odd.Record.ComplexEmbeddingAlgebraic
public import SymPlGH.Paper.Section15StepsBundlesPairRealised

/-!
# Section 15.11, Lemma 15.67: the bundles at their normalized charts

A bundle `X̲` is realised by `ρ_X` on the string `𝒪 ⊗ (Vᵛ V Vᵛ V)ⁿ` with `ρ_X^* ρ_X = ν_X`. Its normalized chart
(`bundleChartA`) is the ambient chart of the string followed by `ν_X^{-1/2} ρ_X` (`bundleNormReal`): an isometry,
vanishing off the typed tuples, with algebraic entries when `ρ_X` has, whose identity is a member
(`bundleChartA_wire`, from the realisable idempotent `ν_X⁻¹ ρ_X ρ_X^*`). The passage of two bundles through one
another is a member at their normalized charts (`bundleCross_mem`), since its realisable reading carries the factor
`(ν_X ν_Y)⁻¹`.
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

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-- **A matrix whose sandwich by two isometric changes of chart is a member is a member at the changed charts.** -/
theorem bank_of_sandwich {l r a b : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {I J I' J' : Type}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {p' : Fin b → R.PortCurrent} {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ}
    {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ} {E : Matrix I I' ℂ} {E' : Matrix J J' ℂ} {X : Matrix J' I' ℂ}
    (h : E' * X * Eᴴ ∈ R.currentCodeMapBank u v p p' A B) : X ∈ R.currentCodeMapBank u v p p' (A * E) (B * E') := by
  obtain ⟨G, g, live, hG⟩ := h
  exact ⟨G, g, live, by rw [hG, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]⟩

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

/-- The realisation of a bundle. -/
abbrev bundleRho : Matrix ((shoreFamily M).Tup bundleSort × strType q (realPow (wordLen B.X.word))) B.L ℂ :=
  bundleReal M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii

/-- The scale of the realisation of a bundle. -/
abbrev bundleNu : ℝ := placeScale pair B.X.word

/-- **The realisation of a bundle is a realisation** with the scale of its string (Lemma 15.57). -/
theorem bundle_isRealisation : IsRealisation (bundleLift M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii)
    (wordLen B.X.word) (bundleRho M B) (bundleNu M B) :=
  (bundle_wire_coarse M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).1.1.1

theorem bundleNu_pos : 0 < bundleNu M B := (bundle_isRealisation M B).1

/-- **The normalized realisation of a bundle**: `ν_X^{-1/2} ρ_X`. -/
def bundleNormReal : Matrix ((shoreFamily M).Tup bundleSort × strType q (realPow (wordLen B.X.word))) B.L ℂ :=
  (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)⁻¹) • bundleRho M B

theorem sqrtNu_ne : (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (bundleNu_pos M B)).ne'

theorem sqrtNu_sq : (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)) * (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)) =
    ((bundleNu M B : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (bundleNu_pos M B).le]

theorem star_sqrtNu_inv : star ((((Real.sqrt (bundleNu M B) : ℝ) : ℂ))⁻¹) = (((Real.sqrt (bundleNu M B) : ℝ) : ℂ))⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The normalized realisation is an isometry. -/
theorem bundleNormReal_iso : (bundleNormReal M B)ᴴ * bundleNormReal M B = 1 := by
  unfold bundleNormReal
  rw [Matrix.conjTranspose_smul, star_sqrtNu_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    (bundle_isRealisation M B).2.1, smul_smul]
  have e : (((Real.sqrt (bundleNu M B) : ℝ) : ℂ))⁻¹ * (((Real.sqrt (bundleNu M B) : ℝ) : ℂ))⁻¹ *
      ((bundleNu M B : ℝ) : ℂ) = 1 := by
    rw [← sqrtNu_sq M B]
    field_simp [sqrtNu_ne M B]
  rw [e, one_smul]

/-- The range projection of the normalized realisation is `ν_X⁻¹ ρ_X ρ_X^*`. -/
theorem bundleNormReal_proj : bundleNormReal M B * (bundleNormReal M B)ᴴ =
    (((bundleNu M B : ℝ) : ℂ)⁻¹) • (bundleRho M B * (bundleRho M B)ᴴ) := by
  unfold bundleNormReal
  rw [Matrix.conjTranspose_smul, star_sqrtNu_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    sqrtNu_sq]

/-- **The normalized chart of a bundle**: the ambient chart of its string followed by the normalized realisation. -/
abbrev bundleChartA : Matrix (Fin (len (bundleAmb M (wordLen B.X.word))) → Fin q ⊕ Fin q) B.L ℂ :=
  bundleAmbChart M (wordLen B.X.word) * bundleNormReal M B

theorem bundleChartA_iso : (bundleChartA M B)ᴴ * bundleChartA M B = 1 :=
  chart_mul_iso _ _ (bundleAmbChart_iso M _) (bundleNormReal_iso M B)

theorem bundleChartA_typed :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores (bundleAmb M (wordLen B.X.word)) j) → ∀ x, bundleChartA M B z x = 0 := by
  intro z hz x
  show (bundleAmbChart M (wordLen B.X.word) * bundleNormReal M B) z x = 0
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun y _ => by rw [bundleAmbChart_typed M _ z hz y, zero_mul]

/-- **The normalized chart has algebraic entries** when the realisation has. -/
theorem bundleChartA_algebraic (hρ : ∀ a b, IsAlgebraic ℚ (bundleRho M B a b)) :
    ∀ z x, IsAlgebraic ℚ (bundleChartA M B z x) := by
  have hs : IsAlgebraic ℚ (((Real.sqrt (bundleNu M B) : ℝ) : ℂ)) := by
    refine IsAlgebraic.of_pow two_pos ?_
    rw [pow_two, sqrtNu_sq]
    obtain ⟨-, t, ht⟩ := placeScale_field M B.X.word
    rw [← ht]
    exact isAlgebraic_complexEmbedding_record _ t
  refine SymPlGH.AlgEntries.mul (bundleAmbChart_algebraic M _) fun a b => ?_
  unfold bundleNormReal
  rw [Matrix.smul_apply, smul_eq_mul]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).mul_mem (mem_algebraicClosure_iff.mpr hs.inv)
    (mem_algebraicClosure_iff.mpr (hρ a b)))

/-- **The identity of a bundle is a member at its normalized chart**: `ρ̂ ρ̂^* = ν_X⁻¹ ρ_X ρ_X^*` is realisable. -/
theorem bundleChartA_wire : (1 : Matrix B.L B.L ℂ) ∈
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (bundleAmb M (wordLen B.X.word)))
      (shores (bundleAmb M (wordLen B.X.word))) (currents (bundleAmb M (wordLen B.X.word)))
      (currents (bundleAmb M (wordLen B.X.word))) (bundleChartA M B) (bundleChartA M B) := by
  apply bank_of_sandwich
  rw [Matrix.mul_one, bundleNormReal_proj]
  exact (bundle_isRealisation M B).2.2.2.bank _ _

variable (B' : BundleData (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) hpc)

/-- **The passage of two bundles through one another is a member at their normalized charts** (Lemma 15.57). -/
theorem bundleCross_mem (lxfer : LocalToFine D period M.X hl hr) :
    bundleCross M xfer roots conj keep positive d B B' ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (bundleAmb M (wordLen B.X.word))) (shores (bundleAmb M (wordLen B'.X.word))))
      (Fin.append (shores (bundleAmb M (wordLen B'.X.word))) (shores (bundleAmb M (wordLen B.X.word))))
      (Fin.append (currents (bundleAmb M (wordLen B.X.word))) (currents (bundleAmb M (wordLen B'.X.word))))
      (Fin.append (currents (bundleAmb M (wordLen B'.X.word))) (currents (bundleAmb M (wordLen B.X.word))))
      (orderedProductChart (bundleChartA M B) (bundleChartA M B'))
      (orderedProductChart (bundleChartA M B') (bundleChartA M B)) := by
  have h := (Corner.bundleCross_realisable M xfer roots conj keep positive d B B' lxfer).2
  have hb := h.bank ((bundleAmb_fits M (wordLen B.X.word)).tensor (bundleAmb_fits M (wordLen B'.X.word)))
    ((bundleAmb_fits M (wordLen B'.X.word)).tensor (bundleAmb_fits M (wordLen B.X.word)))
  rw [WordChart.chartOn_tensor (bundleAmb_fits M (wordLen B.X.word)) (bundleAmb_fits M (wordLen B'.X.word)),
    WordChart.chartOn_tensor (bundleAmb_fits M (wordLen B'.X.word)) (bundleAmb_fits M (wordLen B.X.word)), shores_tensor, shores_tensor, currents_tensor,
    currents_tensor] at hb
  rw [← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker]
  apply bank_of_sandwich
  convert hb using 1
  unfold bundleNormReal
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, star_sqrtNu_inv,
    star_sqrtNu_inv, Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.conjTranspose_kronecker]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.ofReal_mul, mul_inv, ← sqrtNu_sq M B, ← sqrtNu_sq M B', mul_inv, mul_inv]
  ring

/-- A sandwich of a passage reindexed on its middle factor, reindexed back. -/
theorem kron_sandwich_reindex {G L X Y : Type} [Fintype G] [Fintype L] [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (ρ : Matrix G L ℂ) (e : Y ≃ X) (P : Matrix (L × X) (X × L) ℂ) :
    ((ρ ⊗ₖ (1 : Matrix Y Y ℂ)) * P.submatrix (Prod.map id e) (Prod.map e id) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ ρᴴ)).submatrix ((Equiv.refl G).prodCongr e.symm) (e.symm.prodCongr (Equiv.refl G)) =
      (ρ ⊗ₖ (1 : Matrix X X ℂ)) * P * ((1 : Matrix X X ℂ) ⊗ₖ ρᴴ) := by
  ext ⟨g, x⟩ ⟨x', g'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_mul,
    Finset.mul_sum, ite_mul, mul_ite]

/-- The list wire of one number of the kind `b` fits the word of the outer code of `b`. -/
theorem listOne_fits (b : Bool) : ((shoreKindCharts M).listChart ![b]).Fits (outerCodeWord D period b) where
  len_eq := rfl
  shores_eq := by
    funext j
    rw [Fin.fin_one_eq_zero j]
    rfl
  currents_eq := by
    funext j
    rw [Fin.fin_one_eq_zero j]
    rfl

/-- The chart of the list wire of one number, read through the coordinates of the outer code, is its class chart. -/
theorem listOne_chartOn (b : Bool) (z : Fin (len (outerCodeWord D period b)) → Fin q ⊕ Fin q)
    (x : (shoreFamily M).X b) :
    ((shoreKindCharts M).listChart ![b]).chartOn (listOne_fits M b) z ((oneTupEquiv b).symm x) =
      outerCodeChart S.charts b z x := by
  rw [outerCodeChart_eq_kindChart (charts := S.charts) (M := M) b]
  simp only [WordChart.chartOn, Matrix.submatrix_apply, id, KindCharts.listChart, Matrix.of_apply, Fin.prod_univ_one]
  congr 1
  funext j
  rw [Fin.fin_one_eq_zero j]
  rfl

/-- **The passage of an outer code through a bundle is a member at the normalized chart** (Lemma 15.57(ii)):
`(ρ̂ ⊗ 1) τ_b (1 ⊗ ρ̂^*) = ν_X⁻¹ (ρ ⊗ 1) τ_b (1 ⊗ ρ^*)`, realisable. -/
theorem bundleMix_mem (b : Bool) :
    (bundleCodeCarrier M xfer roots conj keep positive d B).pass b ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period b)) (shores (bundleAmb M (wordLen B.X.word))))
      (Fin.append (shores (bundleAmb M (wordLen B.X.word))) (shores (outerCodeWord D period b)))
      (Fin.append (currents (outerCodeWord D period b)) (currents (bundleAmb M (wordLen B.X.word))))
      (Fin.append (currents (bundleAmb M (wordLen B.X.word))) (currents (outerCodeWord D period b)))
      (orderedProductChart (outerCodeChart S.charts b) (bundleChartA M B))
      (orderedProductChart (bundleChartA M B) (outerCodeChart S.charts b)) := by
  have hw := (bundle_wire_coarse M xfer roots conj keep positive d hpc B.X B.i B.hi B.hii).2.1 b
  have hb := hw.2.2.1.bank ((listOne_fits M b).tensor (bundleAmb_fits M (wordLen B.X.word)))
    ((bundleAmb_fits M (wordLen B.X.word)).tensor (listOne_fits M b))
  rw [WordChart.chartOn_tensor (listOne_fits M b) (bundleAmb_fits M (wordLen B.X.word)),
    WordChart.chartOn_tensor (bundleAmb_fits M (wordLen B.X.word)) (listOne_fits M b), shores_tensor,
    shores_tensor, currents_tensor, currents_tensor] at hb
  set e := oneTupEquiv (F := shoreFamily M) b
  have hrc := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts hb rfl rfl
    (u' := Fin.append (shores (outerCodeWord D period b)) (shores (bundleAmb M (wordLen B.X.word))))
    (v' := Fin.append (shores (bundleAmb M (wordLen B.X.word))) (shores (outerCodeWord D period b)))
    (p' := Fin.append (currents (outerCodeWord D period b)) (currents (bundleAmb M (wordLen B.X.word))))
    (q' := Fin.append (currents (bundleAmb M (wordLen B.X.word))) (currents (outerCodeWord D period b)))
    rfl rfl rfl rfl
    (e.symm.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr e.symm)
    (A' := orderedProductChart (outerCodeChart S.charts b) (bundleAmbChart M (wordLen B.X.word)))
    (B' := orderedProductChart (bundleAmbChart M (wordLen B.X.word)) (outerCodeChart S.charts b))
    (by
      ext z ⟨x, y⟩
      simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      congr 1
      exact listOne_chartOn M b _ x)
    (by
      ext z ⟨y, x⟩
      simp only [orderedProductChart, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      congr 1
      exact listOne_chartOn M b _ x)
  have hν := placeScale_field M B.X.word
  obtain ⟨-, t, ht⟩ := hν
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at ht
    exact (bundleNu_pos M B).ne' (by exact_mod_cast ht.symm)
  have hs := SymPlGH.Evaluation.Odd.Record.currentCodeMapBank_smul _ hrc (inv_ne_zero ht0)
  have hO : outerCodeChart S.charts b = outerCodeChart S.charts b * 1 := (Matrix.mul_one _).symm
  rw [hO, ← orderedProductChart_mul_kronecker, ← orderedProductChart_mul_kronecker]
  apply bank_of_sandwich
  convert hs using 1
  rw [map_inv₀, ht, hw.2.2.2]
  have hre := kron_sandwich_reindex (bundleRho M B) e
    ((bundleCodeCarrier M xfer roots conj keep positive d B).pass b)
  erw [hre]
  unfold bundleNormReal
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.conjTranspose_smul, star_sqrtNu_inv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← sqrtNu_sq M B, mul_inv]

section Products

variable (W : BundleWithProduct (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
  (positive := positive) (d := d) hpc)

/-- **The bundled product is a member at the normalized charts up to a nonzero real factor** (Lemmas 15.58 and 15.67),
for a real nonzero `c` with `c • m` a map of `𝔉₀` with the conjugate passages: `ρ̂ (b m) (ρ̂ ⊗ ρ̂)^* = ρ (c m̲) (ρ ⊗ ρ)^*` for `b = c ν^{3/2}`. -/
theorem bundleMul_paid {c : ℂ} (hc0 : c ≠ 0) (hcr : star c = c)
    (hcm : F0MapC (W.B.juxt W.B).X W.B.X (c • W.m)) :
    ∃ b : ℂ, b ≠ 0 ∧ star b = b ∧ b • W.code.m ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (bundleAmb M (wordLen W.B.X.word))) (shores (bundleAmb M (wordLen W.B.X.word))))
      (shores (bundleAmb M (wordLen W.B.X.word)))
      (Fin.append (currents (bundleAmb M (wordLen W.B.X.word))) (currents (bundleAmb M (wordLen W.B.X.word))))
      (currents (bundleAmb M (wordLen W.B.X.word)))
      (orderedProductChart (bundleChartA M W.B) (bundleChartA M W.B)) (bundleChartA M W.B) := by
  have hs := sqrtNu_ne M W.B
  set s : ℂ := ((Real.sqrt (bundleNu M W.B) : ℝ) : ℂ) with hsdef
  have hss : star s = s := by rw [hsdef, Complex.star_def, Complex.conj_ofReal]
  refine ⟨c * (s * s * s), mul_ne_zero hc0 (mul_ne_zero (mul_ne_zero hs hs) hs), ?_, ?_⟩
  · rw [star_mul', hcr, star_mul', star_mul', hss]
  · have h := bundleProduct_realisableC M xfer roots conj keep positive d hpc W.B W.hU hcm (c • W.ml)
      (W.hml.smul' M c)
    have hb := h.bank ((bundleAmb_fits M (wordLen W.B.X.word)).tensor (bundleAmb_fits M (wordLen W.B.X.word)))
      (bundleAmb_fits M (wordLen W.B.X.word))
    rw [WordChart.chartOn_tensor (bundleAmb_fits M (wordLen W.B.X.word)) (bundleAmb_fits M (wordLen W.B.X.word)),
      shores_tensor, currents_tensor] at hb
    rw [← orderedProductChart_mul_kronecker]
    apply bank_of_sandwich
    convert hb using 1
    rw [Matrix.conjTranspose_kronecker (bundleReal M xfer roots conj keep positive d hpc W.B.X W.B.i W.B.hi W.B.hii)]
    show bundleNormReal M W.B * ((c * (s * s * s)) • (W.ml * W.Uᴴ)) *
      (bundleNormReal M W.B ⊗ₖ bundleNormReal M W.B)ᴴ = _
    unfold bundleNormReal
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_smul, star_sqrtNu_inv, Matrix.smul_kronecker,
      Matrix.kronecker_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← hsdef]
    field_simp

/-- The empty string of legs beside the empty string fits the empty word. -/
theorem emptyPair_fits :
    ((emptyWord (R := FramedCyclicPresentation.localPalette D period)).tensor
      ((shoreKindCharts M).legString [])).Fits (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))) where
  len_eq := rfl
  shores_eq := funext fun j => j.elim0
  currents_eq := funext fun j => j.elim0

/-- **The bundled unit is a member at the normalized chart up to a nonzero factor** (Lemmas 15.58 and 15.67): the
unit of `𝒪` read through the realisation of the map `a = u^♮ u_∅`. -/
theorem bundleUnit_paid (lxfer : LocalToFine D period M.X hl hr) :
    ∃ a : ℂ, a ≠ 0 ∧ a • W.code.η ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (bundleAmb M (wordLen W.B.X.word)))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (bundleAmb M (wordLen W.B.X.word)))
      (SymPlGH.Record.Direct.emptyChart q) (bundleChartA M W.B) := by
  obtain ⟨c, hc, hcu⟩ := W.hu
  have hs := sqrtNu_ne M W.B
  set s : ℂ := ((Real.sqrt (bundleNu M W.B) : ℝ) : ℂ) with hsdef
  refine ⟨c * s, mul_ne_zero hc hs, ?_⟩
  have hU := bundleUnit_realisable M xfer roots conj keep positive d hpc lxfer W.B hcu (c • W.fl)
    (W.hfl.smul' M c)
  have hO := unitRealisable_kinds M xfer roots bundleSort
  have hL := legString_wire (M := M) C positive []
  have hc2 := (hO.tensor hL).comp hU
  have hb := hc2.bank (emptyPair_fits M) (bundleAmb_fits M (wordLen W.B.X.word))
  have hrc := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts hb rfl rfl
    (u' := shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (v' := shores (bundleAmb M (wordLen W.B.X.word)))
    (p' := currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
    (q' := currents (bundleAmb M (wordLen W.B.X.word)))
    rfl rfl rfl rfl (Equiv.prodPUnit Unit).symm (Equiv.refl _)
    (A' := SymPlGH.Record.Direct.emptyChart q) (B' := bundleAmbChart M (wordLen W.B.X.word))
    (by
      ext z u
      simp [WordChart.chartOn, WordChart.tensor, emptyWord, KindCharts.legString, SymPlGH.Record.Direct.emptyChart])
    rfl
  have hE : SymPlGH.Record.Direct.emptyChart q = SymPlGH.Record.Direct.emptyChart q * (1 : Matrix Unit Unit ℂ) :=
    (Matrix.mul_one _).symm
  rw [hE]
  apply bank_of_sandwich
  convert hrc using 1
  rw [Matrix.conjTranspose_one, Matrix.mul_one]
  have key : (((realUnitPow M bundleSort pc 0)ᴴ : Matrix ((shoreFamily M).Tup bundleSort)
      ((shoreFamily M).Tup bundleSort × strType q []) ℂ) * (Matrix.of (fun z (_ : Unit) => (shoreFamily M).frameUnit bundleSort z) ⊗ₖ
      (1 : Matrix (strType q []) (strType q []) ℂ))).submatrix id (Equiv.prodPUnit Unit).symm =
      Matrix.of fun _ _ => (1 : ℂ) := by
    ext g u
    simp [realUnitPow, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      CodeFamily.frameUnit]
    rfl
  have e1 : (bundleReal M xfer roots conj keep positive d hpc W.B.X W.B.i W.B.hi W.B.hii *
      (c • W.fl * unitBundleLift M xfer roots conj keep positive d hpc) * ((realUnitPow M bundleSort pc 0)ᴴ :
        Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort × strType q []) ℂ) *
      (Matrix.of (fun z (_ : Unit) => (shoreFamily M).frameUnit bundleSort z) ⊗ₖ
        (1 : Matrix (strType q []) (strType q []) ℂ))).submatrix (Equiv.refl _) (Equiv.prodPUnit Unit).symm =
      bundleReal M xfer roots conj keep positive d hpc W.B.X W.B.i W.B.hi W.B.hii *
        ((c • W.fl * unitBundleLift M xfer roots conj keep positive d hpc) * Matrix.of fun _ _ => (1 : ℂ)) := by
    rw [← key]
    simp only [Equiv.coe_refl, Matrix.mul_assoc]
    rfl
  refine Eq.trans ?_ e1.symm
  have e2 : W.code.η = (W.fl * unitBundleLift M xfer roots conj keep positive d hpc) *
      Matrix.of fun _ (_ : Unit) => (1 : ℂ) := by
    ext x u
    simp [BundleWithProduct.code, bundleUnitVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [e2]
  unfold bundleNormReal
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← hsdef]
  field_simp

end Products

end SymPlGH.Paper.Section15Steps
