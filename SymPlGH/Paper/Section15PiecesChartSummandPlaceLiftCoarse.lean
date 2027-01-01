module

public import SymPlGH.Paper.Section15PiecesChartSummandPlaceLift

/-!
# The coarse labels act realisably on `𝔄̲` (Lemma 15.72, Step 8)

The coarse label `e_h` of the sort `b` acts on `𝔄̲` by `l(α)`, `α = coarseLabelFun b h` a function on `𝒪`; by (11c)
`l(α) x = m̲ (a(α) ⊗ x)` with `a = u^♮ u_∅ : 𝒪 → 𝔄̲`. So the action is the bundled product after the map
`e_h ↦ a(coarseLabelFun b h)`, which is the coarse code carried into `𝒪` (beside the unit of the other coarse code)
followed by `a`: all three are realisable.

* `coarseCode_wire`, `coarseCode_unit`, `coarsePair_realisable`: the coarse codes at their charts, and the two side by
  side as the list wire `𝒪`;
* `coarseLabelMat`, `coarseLabelMat_realisable`: the coarse labels as a realisable map into `𝒪`;
* `zeroAlgUnitMap`, `zeroAlgUnitMap_realisable`, `zeroAlgUnitMap_mulVec`: the map `a`, realisable, and `a(α) = l(α) u̲`;
* `zeroAlg_bimL_eq_mul`, `coarseLabelAct_eq_mul`: `l(α) x = m̲ (a(α) ⊗ x)`;
* `coarseLabelActRealisable_holds`: **`CoarseLabelActRealisable` for both sorts**.

Paper: Lemma 15.72 (Step 8); Lemma 15.58 (11c); Lemma 15.46; Lemma 15.67.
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
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open SymPlGH.TwoSorted.MarkedRectangularOperator (orderedProductChart)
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
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "BA" => gradeZeroAlgBundle M xfer roots conj keep positive d hpc

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cr" => (bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges
  xfer roots C conj keep

local notation "LP" => FramedCyclicPresentation.localPalette D period

set_option quotPrecheck false in
set_option hygiene false in
local notation "CW" => codeWC M xfer roots conj keep positive d lxfer hpc hper

/-! ### The coarse codes at their charts -/

theorem coarseCodeChart_eq (b : Bool) : (Cr).codeChart (Sum.inl b) =
    (outerCodeChart S.charts b : Matrix _ ((Fp).code (Sum.inl b)).H ℂ) := by
  kernel_exact Matrix.mul_one (outerCodeChart S.charts b)

/-- The identity of a coarse code is realisable at its chart. -/
theorem coarseCode_wire (b : Bool) : (CW (Sum.inl b)).Realisable (CW (Sum.inl b)) 1 := by
  show (1 : Matrix ((Fp).code (Sum.inl b)).H ((Fp).code (Sum.inl b)).H ℂ) ∈ (LP).currentCodeMapBank
    (shores ((Cr).amb (Sum.inl b))) (shores ((Cr).amb (Sum.inl b))) (currents ((Cr).amb (Sum.inl b)))
    (currents ((Cr).amb (Sum.inl b))) ((Cr).codeChart (Sum.inl b)) ((Cr).codeChart (Sum.inl b))
  rw [coarseCodeChart_eq M xfer roots conj keep positive d lxfer hpc hper b]
  kernel_exact outerCode_wire xfer S.charts b

/-- The unit of a coarse code is realisable from the empty word. -/
theorem coarseCode_unit (b : Bool) :
    (emptyWord (R := LP)).Realisable (CW (Sum.inl b))
      (Matrix.of fun (_ : ((Fp).code (Sum.inl b)).H) (_ : Unit) => (1 : ℂ)) := by
  show (Matrix.of fun (_ : ((Fp).code (Sum.inl b)).H) (_ : Unit) => (1 : ℂ)) ∈ (LP).currentCodeMapBank
    (emptyWord (R := LP)).side (shores ((Cr).amb (Sum.inl b))) (emptyWord (R := LP)).current
    (currents ((Cr).amb (Sum.inl b))) (emptyWord (R := LP)).chart ((Cr).codeChart (Sum.inl b))
  rw [coarseCodeChart_eq M xfer roots conj keep positive d lxfer hpc hper b]
  have h := outerCode_unit xfer S.charts roots b
  convert h using 3 <;> first | (funext i; exact i.elim0) |
    (ext; simp [emptyWord, SymPlGH.Record.Direct.emptyChart]) | rfl

/-- **The two coarse codes side by side are the list wire `𝒪`**, through the points of `𝒪` as pairs. -/
theorem coarsePair_realisable :
    ((CW (Sum.inl false)).tensor (CW (Sum.inl true))).Realisable ((shoreKindCharts M).listChart bundleSort)
      (Matrix.of fun (z : (shoreFamily M).Tup bundleSort) (p : (shoreFamily M).X false × (shoreFamily M).X true) =>
        if z 0 = p.1 ∧ z 1 = p.2 then (1 : ℂ) else 0) := by
  have w := kindList_one_realisable M xfer bundleSort
  have h : ((CW (Sum.inl false)).tensor (CW (Sum.inl true))).Realisable ((shoreKindCharts M).listChart bundleSort)
      ((1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ).submatrix (Equiv.refl _)
        (bundlePairEquiv (F := shoreFamily M))) := (LP).currentCodeMapBank_recastCuts w rfl rfl
    (u' := ((CW (Sum.inl false)).tensor (CW (Sum.inl true))).side)
    (v' := ((shoreKindCharts M).listChart bundleSort).side)
    (p' := ((CW (Sum.inl false)).tensor (CW (Sum.inl true))).current)
    (q' := ((shoreKindCharts M).listChart bundleSort).current)
    (by funext i; fin_cases i <;> rfl) rfl (by funext i; fin_cases i <;> rfl) rfl
    (bundlePairEquiv (F := shoreFamily M)) (Equiv.refl _)
    (A' := ((CW (Sum.inl false)).tensor (CW (Sum.inl true))).chart)
    (B' := ((shoreKindCharts M).listChart bundleSort).chart)
    (by
      ext w p
      simp only [Matrix.submatrix_apply, WordChart.tensor, KindCharts.listChart, Matrix.of_apply]
      show _ = (Cr).codeChart (Sum.inl false) _ p.1 * (Cr).codeChart (Sum.inl true) _ p.2
      rw [coarseCodeChart_eq M xfer roots conj keep positive d lxfer hpc hper,
        coarseCodeChart_eq M xfer roots conj keep positive d lxfer hpc hper]
      rw [outerCodeChart_eq_kindChart (M := M), outerCodeChart_eq_kindChart (M := M), Fin.prod_univ_two]
      congr 1
      · exact congrArg (fun g => (shoreKindCharts M).kindChart false g p.1)
          (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl)
      · exact congrArg (fun g => (shoreKindCharts M).kindChart true g p.2)
          (funext fun j => by rw [Fin.fin_one_eq_zero j]; rfl))
    rfl
  refine h.of_eq ?_
  ext z p
  simp only [Matrix.submatrix_apply, Equiv.coe_refl, id, Matrix.one_apply, Matrix.of_apply]
  have e := bundleMk_eq_iff (F := shoreFamily M) p.1 p.2 z
  by_cases hz : z 0 = p.1 ∧ z 1 = p.2
  · exact (ite_eq_left_of_eq_true _ _ (eq_true (e.2 hz))).trans (ite_eq_left_of_eq_true _ _ (eq_true hz)).symm
  · exact (ite_eq_right_of_eq_false _ _ (eq_false (fun h' => hz (e.1 h')))).trans
      (ite_eq_right_of_eq_false _ _ (eq_false hz)).symm

/-! ### The coarse labels as functions on `𝒪` -/

/-- **The coarse labels of the sort `b` as a map into `𝒪`**: `e_h ↦ coarseLabelFun b h`. -/
def coarseLabelMat (b : Bool) : Matrix ((shoreFamily M).Tup bundleSort) ((Fp).code (Sum.inl b)).H ℂ :=
  Matrix.of fun z h => coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h z

theorem coarseLabelFun_false_eq (a : ((Fp).code (Sum.inl false)).H) (z : (shoreFamily M).Tup bundleSort) :
    coarseLabelFun M xfer roots conj keep positive d lxfer hpc false a z = if z 0 = a then 1 else 0 := by
  simp only [coarseLabelFun, Finset.sum_apply, bundlePoint_eq, SymPlGH.Evaluation.Odd.Codes.slotPoint,
    ← Finset.mul_sum]
  simp

theorem coarseLabelFun_true_eq (b : ((Fp).code (Sum.inl true)).H) (z : (shoreFamily M).Tup bundleSort) :
    coarseLabelFun M xfer roots conj keep positive d lxfer hpc true b z = if z 1 = b then 1 else 0 := by
  simp only [coarseLabelFun, Finset.sum_apply, bundlePoint_eq, SymPlGH.Evaluation.Odd.Codes.slotPoint,
    ← Finset.sum_mul]
  simp

/-- **The coarse labels of either sort, as a map into `𝒪`, are realisable.** -/
theorem coarseLabelMat_realisable (b : Bool) :
    (CW (Sum.inl b)).Realisable ((shoreKindCharts M).listChart bundleSort)
      (coarseLabelMat M xfer roots conj keep positive d lxfer hpc b) := by
  have hP := coarsePair_realisable M xfer roots conj keep positive d lxfer hpc hper
  cases b
  · have h1 := WordChart.Realisable.unitRight C conj keep
      (coarseCode_wire M xfer roots conj keep positive d lxfer hpc hper false)
    have h2 := (coarseCode_wire M xfer roots conj keep positive d lxfer hpc hper false).tensor
      (coarseCode_unit M xfer roots conj keep positive d lxfer hpc hper true)
    refine ((h1.comp h2).comp hP).of_eq ?_
    ext z a
    simp only [coarseLabelMat, Matrix.of_apply, coarseLabelFun_false_eq, Matrix.mul_apply, coordRelabel_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Equiv.prodPUnit_apply, mul_one, one_mul, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Fintype.univ_punit, Finset.sum_singleton,
      Finset.sum_const_zero, ite_true]
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    by_cases h : z 0 = a <;> simp [h]
  · have h1 := WordChart.Realisable.unitLeft
      (coarseCode_wire M xfer roots conj keep positive d lxfer hpc hper true)
    have h2 := (coarseCode_unit M xfer roots conj keep positive d lxfer hpc hper false).tensor
      (coarseCode_wire M xfer roots conj keep positive d lxfer hpc hper true)
    refine ((h1.comp h2).comp hP).of_eq ?_
    ext z a
    simp only [coarseLabelMat, Matrix.of_apply, coarseLabelFun_true_eq, Matrix.mul_apply, coordRelabel_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    simp only [Equiv.prodPUnit_apply, Equiv.punitProd_apply, mul_one, one_mul, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Fintype.univ_punit, Finset.sum_singleton,
      Finset.sum_const_zero, ite_true]
    by_cases h : z 1 = a <;> simp [h]

/-! ### The map `a : 𝒪 → 𝔄̲` -/

set_option quotPrecheck false in
set_option hygiene false in
local notation "aA" => zeroAlgFl M xfer roots conj keep positive d hpc * unitBundleLift M xfer roots conj keep positive d hpc

/-- **The map `a = u^♮ u_∅ : 𝒪 → 𝔄̲`** ((11c)), on the bundle of the grade-zero algebra. -/
def zeroAlgUnitMap : Matrix (zeroAlgCode M xfer roots conj keep positive d hpc).H ((shoreFamily M).Tup bundleSort) ℂ :=
  zeroAlgFl M xfer roots conj keep positive d hpc * unitBundleLift M xfer roots conj keep positive d hpc

theorem realUnitPow_zero_adj_relabel :
    (realUnitPow M bundleSort pc 0)ᴴ * (coordRelabel (Equiv.prodPUnit ((shoreFamily M).Tup bundleSort)) :
      Matrix ((shoreFamily M).Tup bundleSort × strType q (realPow 0)) ((shoreFamily M).Tup bundleSort) ℂ) = 1 := by
  ext a b
  simp [realUnitPow, coordRelabel_apply, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  change ∑ x : (shoreFamily M).Tup bundleSort, ∑ _u : Unit, _ = _
  simp only [Fintype.univ_unit, Finset.sum_singleton]
  change ∑ x : (shoreFamily M).Tup bundleSort, (if x = b then (if x = a then (1 : ℂ) else 0) else 0) = _
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

include lxfer in
set_option maxHeartbeats 1600000 in
/-- **The map `a = u^♮ u_∅ : 𝒪 → 𝔄̲` is realisable** (Lemma 15.58), up to a nonzero factor, from the list wire to the
normalized chart of `𝔄̲`. -/
theorem zeroAlgUnitMap_realisable : ∃ a : ℂ, a ≠ 0 ∧
    ((shoreKindCharts M).listChart bundleSort).Realisable (bundleWC M (BA))
      (a • zeroAlgUnitMap M xfer roots conj keep positive d hpc) := by
  obtain ⟨cU, hcU0, hcU⟩ := zeroAlgBundle_unit_F0 M xfer roots conj keep positive d hpc
  have hX := bundleUnit_realisable M xfer roots conj keep positive d hpc lxfer (BA) hcU
    (cU • zeroAlgFl M xfer roots conj keep positive d hpc)
    ((zeroAlgFl_spec M xfer roots conj keep positive d hpc).smul' M cU)
  have h1 := WordChart.Realisable.unitRight C conj keep (kindList_one_realisable M xfer bundleSort)
  have h2 := h1.comp hX
  have hb := (LP).currentCodeMapBank_recastCuts h2 rfl (bundleAmb_fits M (wordLen (BA).X.word)).len_eq rfl
    (bundleAmb_fits M (wordLen (BA).X.word)).shores_eq rfl (bundleAmb_fits M (wordLen (BA).X.word)).currents_eq
    (Equiv.refl _) (Equiv.refl _) (A' := ((shoreKindCharts M).listChart bundleSort).chart)
    (B' := bundleAmbChart M (wordLen (BA).X.word)) rfl rfl
  have hs := sqrtNu_ne M (BA)
  set s : ℂ := ((Real.sqrt (bundleNu M (BA)) : ℝ) : ℂ) with hsdef
  refine ⟨s * cU, mul_ne_zero hs hcU0, ?_⟩
  have k := bank_of_sandwich (E := (1 : Matrix ((shoreFamily M).Tup bundleSort) ((shoreFamily M).Tup bundleSort) ℂ))
    (E' := bundleNormReal M (BA)) (X := (s * cU) • aA) (Set.mem_of_eq_of_mem ?_ hb)
  · rw [Matrix.mul_one] at k
    exact k
  · rw [Matrix.conjTranspose_one, Matrix.mul_one]
    simp only [Equiv.coe_refl, Matrix.submatrix_id_id]
    rw [Matrix.mul_assoc _ (realUnitPow M bundleSort pc 0)ᴴ, realUnitPow_zero_adj_relabel, Matrix.mul_one]
    unfold bundleNormReal
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [← hsdef]
    field_simp

set_option maxHeartbeats 1600000 in
/-- **`a` is a map of left modules** ((11c)): `a(α) = l(α) u̲`. -/
theorem zeroAlgUnitMap_mulVec (α : (shoreFamily M).Tup bundleSort → ℂ) :
    zeroAlgUnitMap M xfer roots conj keep positive d hpc *ᵥ α =
      zeroAlgBimL M xfer roots conj keep positive d hpc α *ᵥ
        (zeroAlgUnitMap M xfer roots conj keep positive d hpc *ᵥ fun _ => (1 : ℂ)) := by
  have hu := ((unitBundle_liftedUnit_exists M xfer roots conj keep positive d hpc).choose_spec.1 α).1
  have hf := ((zeroAlgFl_spec M xfer roots conj keep positive d hpc).1 α).1
  have key : zeroAlgUnitMap M xfer roots conj keep positive d hpc * listLeft (shoreFamily M) bundleSort α =
      zeroAlgBimL M xfer roots conj keep positive d hpc α * zeroAlgUnitMap M xfer roots conj keep positive d hpc := by
    unfold zeroAlgUnitMap zeroAlgBimL
    rw [Matrix.mul_assoc, hu, ← Matrix.mul_assoc, hf, Matrix.mul_assoc]
  have h1 : listLeft (shoreFamily M) bundleSort α *ᵥ (fun _ => (1 : ℂ)) = α := by
    funext z
    simp only [listLeft, leftMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, (shoreFamily M).frame_mul_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  calc zeroAlgUnitMap M xfer roots conj keep positive d hpc *ᵥ α =
        zeroAlgUnitMap M xfer roots conj keep positive d hpc *ᵥ (listLeft (shoreFamily M) bundleSort α *ᵥ (fun _ => (1 : ℂ))) := by rw [h1]
    _ = _ := by rw [Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec]

set_option maxHeartbeats 1600000 in
/-- **The left action of `𝒪` is the product with `a(α)`** ((11c)): `l(α) x = m̲ (a(α) ⊗ x)`, from
`m̲ (l(α) ⊗ 1) = l(α) m̲` and the unit law `m̲ (u̲ ⊗ x) = x`. -/
theorem zeroAlg_bimL_eq_mul (α : (shoreFamily M).Tup bundleSort → ℂ) (y y' : (BA).L) :
    (BA).base.Λ.bim.l α y y' = ∑ w, (zeroAlgCode M xfer roots conj keep positive d hpc).m y (w, y') *
      (zeroAlgBimL M xfer roots conj keep positive d hpc α *ᵥ
        (zeroAlgUnitMap M xfer roots conj keep positive d hpc *ᵥ fun _ => (1 : ℂ))) w := by
  have hU := (zeroAlgCode M xfer roots conj keep positive d hpc).supp.leftUnit
  have hB := zeroAlgMul_bimL M xfer roots conj keep positive d hpc α
  have e : (BA).base.Λ.bim.l α = (zeroAlgCode M xfer roots conj keep positive d hpc).m *
      ((zeroAlgBimL M xfer roots conj keep positive d hpc α ⊗ₖ
        (1 : Matrix (BA).L (BA).L ℂ)) * insertLeftUnit (zeroAlgCode M xfer roots conj keep positive d hpc).η) := by
    rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc, hU]
    exact (Matrix.mul_one _).symm
  have e' := congrFun (congrFun e y) y'
  rw [e']
  generalize (zeroAlgCode M xfer roots conj keep positive d hpc).m = m
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, insertLeftUnit,
    Matrix.submatrix_apply, Matrix.one_apply, id, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.univ_unit, Finset.sum_singleton,
    Finset.sum_ite_irrel, Finset.sum_const_zero, bundleUnitVec, Matrix.of_apply, zeroAlgBimL]
  rfl

/-! ### The coarse labels act realisably on `𝔄̲` -/

set_option maxHeartbeats 1600000 in
/-- **The action of a coarse code on `𝔄̲` is the bundled product after the coarse labels**:
`coarseLabelAct b = m̲ ((a ∘ coarseLabelMat b) ⊗ 1)` ((11c): `l(α) x = m̲ (a(α) ⊗ x)`). -/
theorem coarseLabelAct_eq_mul (b : Bool) :
    coarseLabelAct M xfer roots conj keep positive d lxfer hpc b =
      (zeroAlgCode M xfer roots conj keep positive d hpc).m *
        ((zeroAlgUnitMap M xfer roots conj keep positive d hpc * coarseLabelMat M xfer roots conj keep positive d lxfer hpc b) ⊗ₖ
          (1 : Matrix (BA).L (BA).L ℂ)) := by
  ext y ⟨h, y'⟩
  rw [show coarseLabelAct M xfer roots conj keep positive d lxfer hpc b y (h, y') =
    (BA).base.Λ.bim.l (coarseLabelFun M xfer roots conj keep positive d lxfer hpc b h) y y' from rfl,
    zeroAlg_bimL_eq_mul, ← zeroAlgUnitMap_mulVec]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

include lxfer in
set_option maxHeartbeats 1600000 in
/-- **The coarse labels act realisably on `𝔄̲`** (Lemma 15.58 (11c), Lemma 15.46): up to a nonzero scalar, the action
of the coarse code of the sort `b` is realisable from the code beside the normalized chart of `𝔄̲`, as the bundled
product after the realisable map `a` of the coarse labels. -/
theorem coarseLabelActRealisable_holds (b : Bool) :
    CoarseLabelActRealisable M xfer roots conj keep positive d lxfer hpc hper b := by
  obtain ⟨a, ha0, hA⟩ := zeroAlgUnitMap_realisable M xfer roots conj keep positive d lxfer hpc
  have hF := (coarseLabelMat_realisable M xfer roots conj keep positive d lxfer hpc hper b).comp hA
  obtain ⟨cm, hcm0, hcm⟩ := zeroAlgBundle_mul_F0 M xfer roots conj keep positive d hpc
  obtain ⟨bm, hb0, hm⟩ := bundleProductMap_mem M xfer roots conj keep positive d hpc (BA)
    (zeroAlgU_spec M xfer roots conj keep positive d hpc) hcm0 hcm (zeroAlgMl_spec M xfer roots conj keep positive d hpc)
  have hm' : ((bundleWC M (BA)).tensor (bundleWC M (BA))).Realisable (bundleWC M (BA))
      (bm • (zeroAlgCode M xfer roots conj keep positive d hpc).m) := by kernel_exact hm
  have t := (hF.tensor (bundleWC_wire M (BA))).comp hm'
  refine ⟨a * bm, mul_ne_zero ha0 hb0, t.of_eq ?_⟩
  rw [coarseLabelAct_eq_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_kronecker, smul_smul]

end SymPlGH.Paper.Section15Steps
