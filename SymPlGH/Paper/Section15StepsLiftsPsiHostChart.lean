module

public import SymPlGH.Paper.Section15StepsLiftsPsiHostAction
public import SymPlGH.Paper.Section15StepsLiftsOnePlaceMapRule
public import SymPlGH.Paper.Section15StepsLiftsRulesConcrete
public import SymPlGH.Paper.Section15StepsDoubledChartLegs

/-!
# Lemma 15.61: the passage of an object of grade zero through the host, read on the chart

At a place `p_c` with the passages of Lemma 15.39, let `F = E (𝟙 ⊗ χ) : F_R F_L → E` be the chart `χ` of the doubled
wire (`chartLegs`) with the lists at the place, cut to the host `E = (V Vᵛ)^c` (`chartHost`), `F(e_w) = p_c ⊗ χ(e_w)`.
It is realisable and carries the vector `𝟙` of the string `F_R F_L` to `√f` times the unit of the host, transparent
for the fine classes. By the map rule (Lemma 15.41) for every string `L` with its part of grade zero `P`,
`c_{L, E} (1 ⊗ F) (P ⊗ 1) = (F ⊗ 1) c_{L, F_R F_L} (P ⊗ 1)` (`mapRule_of_anchor`, `chartHost_mapRule`), and so the
passage of an object `X` of grade zero through the host, read on the chart, is its passage through the string
`F_R F_L` compressed to `X` (`GradeZeroRange.passHost_chartHost`):

  `c_{X,E} (1 ⊗ F) = (F ⊗ 1) (1 ⊗ ι^*) c_{L, F_R F_L} (ι ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section MapRule

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed WordChart SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {N : ℕ} (sort : Fin (N + 1) → Bool)
  {d : FineCodeData M.X S.charts.right S.charts.left}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer roots conj keep in
/-- **The map rule from a string `W` to a string `T` returning to the place, at an anchor** (Lemma 15.41): for a
realisable map `F : W → T^c` cut to the place that carries the vector `𝟙` of `W` to a nonzero vector transparent for
the passages of the fine classes through `T^c`, and every string `L` with its part of grade zero `P`,
`c_{L, T^c} (1 ⊗ F) (P ⊗ 1) = (F ⊗ 1) c_{L, W} (P ⊗ 1)`. -/
theorem mapRule_of_anchor (positive : 0 < q) (lxfer : LocalToFine D period M.X hl hr)
    {pc : G → ℂ} (hpc : IsPlace M sort pc)
    {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}
    (T : List Bool) {W : List FineLetter} (F : Matrix (G × strType q T) (stringWire d W) ℂ)
    (hFr : (stringWC M (d := d) W).Realisable ((LC).tensor (Ls T)) F)
    (hRF : returning (shoreKindCharts M) sort pc T * F = F)
    (hvt2 : ∀ b, Transparent (finePassOf (FPc T) b) (F *ᵥ fun _ => 1))
    (hFv0 : F *ᵥ (fun _ => (1 : ℂ)) ≠ 0)
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    stringPass d (finePassOf (FPc T)) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ F) *
        (Pz.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) =
      (F ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        stringCross d L W * (Pz.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) := by
  have hfF := lxfer.mem_lift hFr
  rw [show (fun i => liftCurrent (FramedCyclicPresentation.localPalette D period) hl hr
      ((stringWC M (d := d) W).current i)) = 0 from funext fun i => liftCurrent_zero _ hl hr] at hfF
  obtain ⟨hlf, hrf, hcent⟩ := isPlace_facts hpc
  let W₂ := (FPc T).toOn
    (kindList_returning_realisable M xfer roots conj keep sort positive hpc T)
    (returning_herm_of hpc _) (returning_idem_of hpc _)
    (fun η => returning_comm (shoreKindCharts M) sort pc _ hcent η)
  have hW₂ : ∀ b, finePassOfOn W₂ b = finePassOf (FPc T) b := by
    intro b; cases b <;> rfl
  have hc₁ : ∀ b, PassageOnRange (1 : Matrix (stringWire d W) (stringWire d W) ℂ) ((stringWireA d W).pass b) :=
    fun b => passageOnRange_one_of_blocks ((stringWireA d W).pass_blocks b)
  have hc₁r : ∀ b, (stringWireA d W).pass b ∈ M.X.palette.currentCodeMapBank
      (Fin.append (fun _ : Fin 1 => d.F.shore b) (stringWord d W))
      (Fin.append (stringWord d W) (fun _ : Fin 1 => d.F.shore b)) (Fin.append 0 0) (Fin.append 0 0)
      (orderedProductChart (d.F.chart b) (stringChart d W)) (orderedProductChart (stringChart d W) (d.F.chart b)) := by
    intro b
    rw [fin_append_zero_zero, fin_append_zero_zero]
    exact (stringWireA d W).pass_actual b
  have hvt2' : ∀ b, Transparent (finePassOfOn W₂ b) (F *ᵥ fun _ => 1) := by
    intro b; rw [hW₂]; exact hvt2 b
  have hvt1 : ∀ b, Transparent ((stringWireA d W).pass b) (fun _ => 1) := stringWireA_ones d W
  have hF0 : F ≠ 0 := fun h0 => hFv0 (by rw [h0, Matrix.zero_mulVec])
  have hfQ : returning (shoreKindCharts M) sort pc T * F * 1 = F := by rw [Matrix.mul_one, hRF]
  have hc₂ := finePassOfOn_onRange W₂
  have ht₁ := transparent_stringPass (d := d) (fun b => (hc₁ b).1) (Matrix.one_mulVec _) hvt1 L
  have hFv' : returning (shoreKindCharts M) sort pc T *ᵥ (F *ᵥ fun _ => 1) = F *ᵥ fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, hRF]
  have ht₂ := transparent_stringPass (d := d) (fun b => (hc₂ b).1) hFv' hvt2' L
  have hstr : stringCross d L W = stringPass d (stringWireA d W).pass L := rfl
  rw [hstr]
  have hW₂f : finePassOf (FPc T) = finePassOfOn W₂ := funext fun b => (hW₂ b).symm
  rw [hW₂f]
  cases L with
  | nil =>
      ext ⟨t, a⟩ ⟨x, t'⟩
      simp only [stringPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  | cons l L =>
      obtain ⟨V, hV⟩ := local_passesVectorOn_all d (stringChart_isometry d W)
        (listedChart (M := M) (sort := sort) T).iso (stringWire_one_mem d W)
        (lxfer.mem_lift W₂.Q_real) hc₁ hc₂ hc₁r (finePassOfOn_mem lxfer W₂) (Matrix.one_mulVec _) W₂.seed_mem
        (stringOnes_ne d W) W₂.seed_ne hvt1 (finePassOfOn_seed W₂) hfF hF0 hfQ
        ((stringWireA_bothSides d W).1 false true (by decide)) W₂.braid (l :: L) Pz
      have h := string_map_rule_range (Matrix.conjTranspose_one) (Matrix.one_mul 1) W₂.Q_herm W₂.Q_idem hc₁
        hc₂ l L F (Matrix.mul_one F) hRF Pz.P V hV
      have hVP := map_rule_unit_of_transparent _ _ F Pz.P V h (fun _ => 1) ht₁ ht₂ hFv0
      rw [hVP] at h
      exact h

end MapRule


section Chart

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed WordChart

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
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

/-- **The chart of the doubled wire in the host** (Lemma 15.61): `F = E (𝟙 ⊗ χ) : F_R F_L → E`, the chart `χ` beside
the unit of the lists, cut to the host `E = (V Vᵛ)^c`. -/
def chartHost (pc : G → ℂ) : Matrix (G × strType q (padded [])) (stringWire d chartWord) ℂ :=
  returning (shoreKindCharts M) sort pc (padded []) * Matrix.of fun p w => chartLegs M d p.2 w

variable {M d sort}

theorem chartHost_returning {pc : G → ℂ} (hpc : IsPlace M sort pc) :
    returning (shoreKindCharts M) sort pc (padded []) * chartHost M d sort pc = chartHost M d sort pc := by
  rw [chartHost, ← Matrix.mul_assoc,
    returning_idem (shoreKindCharts M) sort pc (padded []) (isPlace_letterFacts M sort pc hpc).1]

/-- **The entries of the chart in the host**: `F(e_w) = p_c ⊗ χ(e_w)`. -/
theorem chartHost_apply {pc : G → ℂ} (hpc : IsPlace M sort pc) (p : G × strType q (padded [])) (w : stringWire d chartWord) :
    chartHost M d sort pc p w = pc p.1 * chartLegs M d p.2 w := by
  have hR : returning (shoreKindCharts M) sort pc (padded []) =
      listLeft (shoreFamily M) sort pc ⊗ₖ (chartLegs M d * (chartLegs M d)ᴴ) := returning_chart (M := M) (d := d) hpc
  have hiso := chartLegs_isometry (M := M) (d := d)
  unfold chartHost
  rw [hR]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.of_apply]
  have e : ∑ t, (chartLegs M d * (chartLegs M d)ᴴ) p.2 t * chartLegs M d t w = chartLegs M d p.2 w := by
    have := congrFun (congrFun (show chartLegs M d * (chartLegs M d)ᴴ * chartLegs M d = chartLegs M d by
      rw [Matrix.mul_assoc, hiso, Matrix.mul_one]) p.2) w
    rw [Matrix.mul_apply] at this
    exact this
  simp only [mul_assoc, ← Finset.mul_sum, e]
  rw [← Finset.sum_mul, listLeft_rowSum_eq]

include xfer roots conj keep positive in
/-- **The chart in the host is realisable**: `𝟙 ⊗ χ` followed by the cut to the place. -/
theorem chartHost_realisable {pc : G → ℂ} (hpc : IsPlace M sort pc) :
    (stringWC M (d := d) chartWord).Realisable ((LC).tensor (Ls (padded []))) (chartHost M d sort pc) := by
  have h1 := (stringWC_wire M xfer d chartWord).unitLeft
  have h2 := (unitRealisable_kinds M xfer roots sort).tensor
    (chartLegs_realisable (M := M) (d := d) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
      (positive := positive))
  have h3 := kindList_returning_realisable M xfer roots conj keep sort positive hpc (padded [])
  refine ((h1.comp h2).comp h3).of_eq ?_
  unfold chartHost
  congr 1
  ext ⟨g, t⟩ w
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, coordRelabel, Equiv.punitProd, Equiv.prodPUnit,
    Matrix.one_apply, CodeFamily.frameUnit, Fintype.sum_prod_type]

/-- **The chart carries `𝟙` to `√f` times the unit of the host.** -/
theorem chartHost_ones {pc : G → ℂ} :
    chartHost M d sort pc *ᵥ (fun _ => 1) =
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) • hostUnit M sort pc := by
  unfold chartHost hostUnit
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  funext ⟨g, t⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [chartLegs_rowSum]
  obtain ⟨a, b, u⟩ := t
  simp [paddedEquiv, strAppendEquiv]
  rfl

include xfer roots conj keep positive in
/-- **The image of `𝟙` is transparent** for the fine classes passing the host. -/
theorem chartHost_transparent {pc : G → ℂ} (hpc : IsPlace M sort pc) (b : Bool) :
    Transparent (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])) b)
      (chartHost M d sort pc *ᵥ fun _ => 1) := by
  rw [chartHost_ones]
  exact (Corner.bothSides_host_transparent (M := M) (xfer := xfer) (roots := roots) (conj := conj) (keep := keep)
    (positive := positive) (d := d) hpc b).smul _

include xfer roots conj keep positive in
/-- **The image of `𝟙` is not zero.** -/
theorem chartHost_ones_ne {pc : G → ℂ} (hpc : IsPlace M sort pc) : chartHost M d sort pc *ᵥ (fun _ => (1 : ℂ)) ≠ 0 := by
  rw [chartHost_ones]
  have hf : ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.mpr (fnum_pos S.charts.right S.charts.left)
    exact_mod_cast this.ne'
  have hu := hostUnit_ne_zero hpc
    (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])).seed
    (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])).seed_mem
    (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])).seed_ne
  exact smul_ne_zero hf hu

include xfer roots conj keep positive in
/-- **The map rule for the chart in the host** (Lemmas 15.41, 15.61): for every string `L` with its part of grade
zero `P`, `c_{L, E} (1 ⊗ F) (P ⊗ 1) = (F ⊗ 1) c_{L, F_R F_L} (P ⊗ 1)`. -/
theorem chartHost_mapRule (lxfer : LocalToFine D period M.X hl hr) {pc : G → ℂ} (hpc : IsPlace M sort pc)
    (L : List FineLetter) (Pz : GradeZeroString d L) :
    stringPass d (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded []))) L *
        ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ chartHost M d sort pc) *
        (Pz.P ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) =
      (chartHost M d sort pc ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) *
        stringCross d L chartWord * (Pz.P ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) :=
  mapRule_of_anchor M xfer roots conj keep sort positive lxfer hpc (padded []) (chartHost M d sort pc)
    (chartHost_realisable xfer roots conj keep positive hpc) (chartHost_returning hpc)
    (chartHost_transparent xfer roots conj keep positive hpc) (chartHost_ones_ne xfer roots conj keep positive hpc) L Pz

/-- The inclusion of an object of grade zero is fixed by the part of grade zero. -/
theorem GradeZeroRange.part_incl {pc : G → ℂ}
    {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRange M d sort pc FP) : X.part.P * X.incl = X.incl := by
  rcases X.admitted with h | ⟨h, -, -⟩
  · rw [← h, Matrix.mul_assoc, X.iso, Matrix.mul_one]
  · calc X.part.P * X.incl = X.part.P * (X.incl * X.inclᴴ) * X.incl := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, X.iso, Matrix.mul_one]
      _ = X.incl := by rw [h, Matrix.mul_assoc, X.iso, Matrix.mul_one]

include xfer roots conj keep positive in
/-- **The passage of an object of grade zero through the host, read on the chart** (Lemma 15.61):
`c_{X,E} (1 ⊗ F) = (F ⊗ 1) (1 ⊗ ι^*) c_{L, F_R F_L} (ι ⊗ 1)`, `L` the string of `X` and `ι` its inclusion. -/
theorem GradeZeroRange.passHost_chartHost (lxfer : LocalToFine D period M.X hl hr) {pc : G → ℂ}
    (hpc : IsPlace M sort pc)
    (X : GradeZeroRange M d sort pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded T))) :
    X.pass [] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ chartHost M d sort pc) =
      (chartHost M d sort pc ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
        (((1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ) ⊗ₖ X.inclᴴ) *
          stringCross d X.word chartWord *
          (X.incl ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ))) := by
  set F := chartHost M d sort pc with hF
  have hRF : returning (shoreKindCharts M) sort pc (padded []) * F = F := chartHost_returning hpc
  have hrule := chartHost_mapRule xfer roots conj keep positive lxfer hpc X.word X.part
  have hPi := X.part_incl
  set SP := stringPass d (finePassOf (Corner.bothSidesFP M xfer roots conj keep positive d sort hpc (padded [])))
    X.word with hSP
  have hpass : X.pass [] = ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ) ⊗ₖ
      X.inclᴴ) * SP * (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ)) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded [])) := rfl
  have s1 : ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning (shoreKindCharts M) sort pc (padded [])) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F) = (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hRF]
  have s2 : (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ)) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F) =
      ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ F) *
        (X.part.P ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) *
        (X.incl ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPi,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have s3 : ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ) ⊗ₖ X.inclᴴ) *
      (F ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) =
      (F ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
        ((1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ) ⊗ₖ X.inclᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  have s4 : (X.part.P ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) *
      (X.incl ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) =
      X.incl ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hPi, Matrix.one_mul]
  calc X.pass [] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F)
      = ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ) ⊗ₖ X.inclᴴ) *
          (SP * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ F) *
            (X.part.P ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ))) *
          (X.incl ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) := by
        rw [hpass, Matrix.mul_assoc _ _ ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F), s1, Matrix.mul_assoc _ (X.incl ⊗ₖ _), s2]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ) ⊗ₖ X.inclᴴ) *
          ((F ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) * stringCross d X.word chartWord *
            (X.part.P ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ))) *
          (X.incl ⊗ₖ (1 : Matrix (stringWire d chartWord) (stringWire d chartWord) ℂ)) := by
        rw [hSP, hrule]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [s4, ← Matrix.mul_assoc (((1 : Matrix _ _ ℂ) ⊗ₖ X.inclᴴ)), s3]
        simp only [Matrix.mul_assoc]

end Chart

end SymPlGH.Paper.Section15Steps
