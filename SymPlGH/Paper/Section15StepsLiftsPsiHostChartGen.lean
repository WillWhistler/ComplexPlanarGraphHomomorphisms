module

public import SymPlGH.Paper.Section15StepsLiftsPsiHostChart
public import SymPlGH.Paper.Section15StepsLiftsPsiHostActionGen
public import SymPlGH.Paper.Section15StepsLiftsLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLocalNeutralGen
public import SymPlGH.Paper.Section15StepsLiftsPassesOnGen
public import SymPlGH.Paper.Section15StepsLiftsSecondWaySeedGen
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLawsGen
public import SymPlGH.Paper.Section15StepsLiftsLetterReadoutPlaceGen

/-!
# Lemma 15.61: the passage of an object of grade zero through the host, read on a chart, for charts with either leg

The statements of `Section15StepsLiftsPsiHostChart`, for charts `K` of the shore with the laws of the legs at the
place (`LegPlaceLaws K sort pc`), and for a chart `χ : W → E⁰` of a string `W` of fine classes on the string of the
host (for the charts of the shore, `W = F_R F_L` and `χ` the chart of the doubled wire). Each name carries the suffix
`Gen`.

* `mapRule_of_anchorGen`: the map rule (Lemma 15.41) from a string `W` to a string returning to the place, at an
  anchor;
* `chartHostGen`: `F = E (𝟙 ⊗ χ) : W → E`, the chart beside the unit of the lists cut to the host;
* `GradeZeroRangeGen.passHost_chartHostGen`: `c_{X,E} (1 ⊗ F) = (F ⊗ 1) (1 ⊗ ι^*) c_{L, W} (ι ⊗ 1)`, when `χ` is
  realisable and its row sums are a nonzero multiple of the cup, and the unit of the host is transparent for the
  passages of the fine classes.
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
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {N : ℕ} {sort : Fin (N + 1) → Bool}
  {d : FineCodeData M.X S.charts.right S.charts.left}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The map rule from a string `W` to a string returning to the place, at an anchor** (Lemma 15.41), for charts
with the laws of the legs: for a realisable map `F : W → T^c` cut to the place that carries the vector `𝟙` of `W` to a
nonzero vector transparent for the passages of the fine classes through `T^c`, and every string `L` with its part of
grade zero `P`, `c_{L, T^c} (1 ⊗ F) (P ⊗ 1) = (F ⊗ 1) c_{L, W} (P ⊗ 1)`. -/
theorem mapRule_of_anchorGen (lxfer : LocalToFine D period M.X hl hr)
    {pc : G → ℂ} (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    {T : List Bool} (FPc : FinePasses K sort (shoreFineWires M d) pc T) {W : List FineLetter}
    (F : Matrix (G × strType q T) (stringWire d W) ℂ)
    (hFr : (stringWC M (d := d) W).Realisable ((K.listChart sort).tensor (K.legString T)) F)
    (hRF : returning K sort pc T * F = F)
    (hvt2 : ∀ b, Transparent (finePassOfGen FPc b) (F *ᵥ fun _ => 1))
    (hFv0 : F *ᵥ (fun _ => (1 : ℂ)) ≠ 0)
    (Lf : List FineLetter) (Pz : GradeZeroString d Lf) :
    stringPass d (finePassOfGen FPc) Lf *
        ((1 : Matrix (stringWire d Lf) (stringWire d Lf) ℂ) ⊗ₖ F) *
        (Pz.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) =
      (F ⊗ₖ (1 : Matrix (stringWire d Lf) (stringWire d Lf) ℂ)) *
        stringCross d Lf W * (Pz.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) := by
  have hfF := lxfer.mem_lift hFr
  rw [show (fun i => liftCurrent (FramedCyclicPresentation.localPalette D period) hl hr
      ((stringWC M (d := d) W).current i)) = 0 from funext fun i => liftCurrent_zero _ hl hr] at hfF
  obtain ⟨hlf, hrf, hcent⟩ := isPlace_facts hpc
  let W₂ := FPc.toOn (L.returning_realisable T)
    (returning_herm_ofGen (K := K) hpc _) (returning_idem_ofGen (K := K) hpc _)
    (fun η => returning_comm K sort pc _ hcent η)
  have hW₂ : ∀ b, finePassOfOnGen W₂ b = finePassOfGen FPc b := by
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
  have hvt2' : ∀ b, Transparent (finePassOfOnGen W₂ b) (F *ᵥ fun _ => 1) := by
    intro b; rw [hW₂]; exact hvt2 b
  have hvt1 : ∀ b, Transparent ((stringWireA d W).pass b) (fun _ => 1) := stringWireA_ones d W
  have hF0 : F ≠ 0 := fun h0 => hFv0 (by rw [h0, Matrix.zero_mulVec])
  have hfQ : returning K sort pc T * F * 1 = F := by rw [Matrix.mul_one, hRF]
  have hc₂ := finePassOfOn_onRangeGen W₂
  have ht₁ := transparent_stringPass (d := d) (fun b => (hc₁ b).1) (Matrix.one_mulVec _) hvt1 Lf
  have hFv' : returning K sort pc T *ᵥ (F *ᵥ fun _ => 1) = F *ᵥ fun _ => 1 := by
    rw [Matrix.mulVec_mulVec, hRF]
  have ht₂ := transparent_stringPass (d := d) (fun b => (hc₂ b).1) hFv' hvt2' Lf
  have hstr : stringCross d Lf W = stringPass d (stringWireA d W).pass Lf := rfl
  rw [hstr]
  have hW₂f : finePassOfGen FPc = finePassOfOnGen W₂ := funext fun b => (hW₂ b).symm
  rw [hW₂f]
  cases Lf with
  | nil =>
      ext ⟨t, a⟩ ⟨x, t'⟩
      simp only [stringPass, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  | cons l Lf =>
      obtain ⟨V, hV⟩ := local_passesVectorOn_all d (stringChart_isometry d W)
        (listedChartGen (M := M) (K := K) (sort := sort) T).iso (stringWire_one_mem d W)
        (lxfer.mem_lift W₂.Q_real) hc₁ hc₂ hc₁r (finePassOfOn_memGen lxfer W₂) (Matrix.one_mulVec _) W₂.seed_mem
        (stringOnes_ne d W) W₂.seed_ne hvt1 (finePassOfOn_seedGen W₂) hfF hF0 hfQ
        ((stringWireA_bothSides d W).1 false true (by decide)) W₂.braid (l :: Lf) Pz
      have h := string_map_rule_range (Matrix.conjTranspose_one) (Matrix.one_mul 1) W₂.Q_herm W₂.Q_idem hc₁
        hc₂ l Lf F (Matrix.mul_one F) hRF Pz.P V hV
      have hVP := map_rule_unit_of_transparent _ _ F Pz.P V h (fun _ => 1) ht₁ ht₂ hFv0
      rw [hVP] at h
      exact h

end MapRule

section Chart

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed WordChart

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] {M : pair.ShoreMatrices C finite S.charts}
  {K : KindCharts (FramedCyclicPresentation.localPalette D period) (shoreFamily M) q}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {d : FineCodeData M.X S.charts.right S.charts.left}
  {N : ℕ} {sort : Fin (N + 1) → Bool}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

variable (K sort) in
/-- **A chart in the host** (Lemma 15.61): `F = E (𝟙 ⊗ χ) : W → E`, a chart `χ` of a string `W` of fine classes on
the string of the host, beside the unit of the lists, cut to the host `E`. -/
def chartHostGen (pc : G → ℂ) {W : List FineLetter} (χ : Matrix (strType q (padded [])) (stringWire d W) ℂ) :
    Matrix (G × strType q (padded [])) (stringWire d W) ℂ :=
  returning K sort pc (padded []) * Matrix.of fun p w => χ p.2 w

theorem chartHost_returningGen {pc : G → ℂ} (hpc : IsPlace M sort pc) {W : List FineLetter}
    (χ : Matrix (strType q (padded [])) (stringWire d W) ℂ) :
    returning K sort pc (padded []) * chartHostGen K sort pc χ = chartHostGen K sort pc χ := by
  rw [chartHostGen, ← Matrix.mul_assoc, returning_idem_ofGen (K := K) hpc]

/-- **The chart in the host is realisable**, for a realisable chart `χ`. -/
theorem chartHost_realisableGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) {W : List FineLetter}
    (xfer : FineToLocal D period M.X hl hr) {χ : Matrix (strType q (padded [])) (stringWire d W) ℂ}
    (hχ : (stringWC M (d := d) W).Realisable (K.legString (padded [])) χ) :
    (stringWC M (d := d) W).Realisable ((K.listChart sort).tensor (K.legString (padded [])))
      (chartHostGen K sort pc χ) := by
  have h1 := (stringWC_wire M xfer d W).unitLeft
  have h2 := (unitRealisable_kindsGen (M := M) (K := K) (sort := sort) L).tensor hχ
  have h3 := L.returning_realisable (padded [])
  refine ((h1.comp h2).comp h3).of_eq ?_
  unfold chartHostGen
  congr 1
  ext ⟨g, t⟩ w
  simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, coordRelabel, Equiv.punitProd, Equiv.prodPUnit,
    Matrix.one_apply, CodeFamily.frameUnit, Fintype.sum_prod_type]

/-- **The chart carries `𝟙` to a multiple of the unit of the host**, when the row sums of `χ` are that multiple
of the cup. -/
theorem chartHost_onesGen {pc : G → ℂ} {W : List FineLetter} {χ : Matrix (strType q (padded [])) (stringWire d W) ℂ}
    {κ : ℂ} (hχ1 : ∀ t, ∑ x, χ t x = κ * if (paddedEquiv [] t).1 = (paddedEquiv [] t).2.2 then 1 else 0) :
    chartHostGen K sort pc χ *ᵥ (fun _ => 1) = κ • hostUnitGen M K sort pc := by
  unfold chartHostGen hostUnitGen
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  funext ⟨g, t⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  exact hχ1 t

/-- **The unit of the host is not zero**, as soon as some vector of the host is fixed by the place and not zero. -/
theorem hostUnit_ne_zeroGen {pc : G → ℂ} (L : LegPlaceLaws K sort pc) (s : G × strType q (padded []) → ℂ)
    (hs : returning K sort pc (padded []) *ᵥ s = s) (hs0 : s ≠ 0) : hostUnitGen M K sort pc ≠ 0 := by
  obtain ⟨hp, -⟩ := isPlace_letterFacts M sort pc L.isPlace
  obtain ⟨⟨g, t⟩, hgt⟩ : ∃ p, s p ≠ 0 := by
    by_contra h; push Not at h; exact hs0 (funext h)
  have hpg : ∃ g', pc g' ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : pc = 0 := funext h
    have hl : adjLeft (Y := strType q (padded [])) (shoreFamily M) sort pc = 0 := by
      rw [(isLeftActionOf_adjLeft (sort := sort)).expand pc, h0]
      simp
    apply hs0
    rw [← hs]
    unfold returning returnProj
    rw [hl, Matrix.zero_mul, Matrix.zero_mulVec]
  obtain ⟨g', hg'⟩ := hpg
  intro he
  have e := congrFun he (g', (t.1, (t.1, ())))
  rw [hostUnit_eqGen (K := K) (L := L) M sort pc hp] at e
  simp [hostUnitCup] at e
  exact hg' e

/-- The inclusion of an object of grade zero is fixed by the part of grade zero. -/
theorem GradeZeroRangeGen.part_inclGen {pc : G → ℂ}
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRangeGen M K d sort pc FP) : X.part.P * X.incl = X.incl := by
  rcases X.admitted with h | ⟨h, -, -⟩
  · rw [← h, Matrix.mul_assoc, X.iso, Matrix.mul_one]
  · calc X.part.P * X.incl = X.part.P * (X.incl * X.inclᴴ) * X.incl := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, X.iso, Matrix.mul_one]
      _ = X.incl := by rw [h, Matrix.mul_assoc, X.iso, Matrix.mul_one]

/-- **The passage of an object of grade zero through a string `W`, compressed to the object**:
`c_{X,W} = (1 ⊗ ι^*) c_{L,W} (ι ⊗ 1)`. -/
abbrev GradeZeroRangeGen.crossGen {pc : G → ℂ}
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (X : GradeZeroRangeGen M K d sort pc FP) (W : List FineLetter) :
    Matrix (stringWire d W × X.Xo) (X.Xo × stringWire d W) ℂ :=
  ((1 : Matrix (stringWire d W) (stringWire d W) ℂ) ⊗ₖ X.inclᴴ) *
    stringCross d X.word W * (X.incl ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ))

/-- **The passage of an object of grade zero through the host, read on a chart** (Lemma 15.61), for charts with the
laws of the legs: for a realisable chart `χ : W → E⁰` whose row sums are a nonzero multiple of the cup, when the
unit of the host is transparent for the passages of the fine classes through the host,
`c_{X,E} (1 ⊗ F) = (F ⊗ 1) (1 ⊗ ι^*) c_{L, W} (ι ⊗ 1)`, `F = E (𝟙 ⊗ χ)`, `L` the string of `X` and `ι` its
inclusion. -/
theorem GradeZeroRangeGen.passHost_chartHostGen (lxfer : LocalToFine D period M.X hl hr)
    (xfer : FineToLocal D period M.X hl hr) {pc : G → ℂ} (hpc : IsPlace M sort pc) (L : LegPlaceLaws K sort pc)
    {FP : ∀ T : List Bool, FinePasses K sort (shoreFineWires M d) pc (padded T)}
    (htr : ∀ b, Transparent (finePassOfGen (FP []) b) (hostUnitGen M K sort pc))
    {W : List FineLetter} {χ : Matrix (strType q (padded [])) (stringWire d W) ℂ}
    (hχ : (stringWC M (d := d) W).Realisable (K.legString (padded [])) χ) {κ : ℂ} (hκ : κ ≠ 0)
    (hχ1 : ∀ t, ∑ x, χ t x = κ * if (paddedEquiv [] t).1 = (paddedEquiv [] t).2.2 then 1 else 0)
    (X : GradeZeroRangeGen M K d sort pc FP) :
    X.pass [] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ chartHostGen K sort pc χ) =
      (chartHostGen K sort pc χ ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) * X.crossGen W := by
  set F := chartHostGen K sort pc χ with hF
  have hRF : returning K sort pc (padded []) * F = F := chartHost_returningGen hpc χ
  have hones := chartHost_onesGen (K := K) (sort := sort) (pc := pc) hχ1
  have hu0 := hostUnit_ne_zeroGen L (FP []).seed (FP []).seed_mem (FP []).seed_ne
  have hrule := mapRule_of_anchorGen lxfer hpc L (FP []) F (chartHost_realisableGen L xfer hχ) hRF
    (fun b => by rw [hones]; exact (htr b).smul _) (by rw [hones]; exact smul_ne_zero hκ hu0) X.word X.part
  have hPi := X.part_inclGen
  set SP := stringPass d (finePassOfGen (FP [])) X.word with hSP
  have hpass : X.pass [] = ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ) ⊗ₖ
      X.inclᴴ) * SP * (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ)) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning K sort pc (padded [])) := rfl
  have s1 : ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ returning K sort pc (padded [])) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F) = (1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hRF]
  have s2 : (X.incl ⊗ₖ (1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ)) *
      ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F) =
      ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ F) *
        (X.part.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) *
        (X.incl ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hPi,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have s3 : ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ) ⊗ₖ X.inclᴴ) *
      (F ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) =
      (F ⊗ₖ (1 : Matrix X.Xo X.Xo ℂ)) *
        ((1 : Matrix (stringWire d W) (stringWire d W) ℂ) ⊗ₖ X.inclᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  have s4 : (X.part.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) *
      (X.incl ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) =
      X.incl ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ) := by
    rw [← Matrix.mul_kronecker_mul, hPi, Matrix.one_mul]
  calc X.pass [] * ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F)
      = ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ) ⊗ₖ X.inclᴴ) *
          (SP * ((1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ) ⊗ₖ F) *
            (X.part.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ))) *
          (X.incl ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) := by
        rw [hpass, Matrix.mul_assoc _ _ ((1 : Matrix X.Xo X.Xo ℂ) ⊗ₖ F), s1, Matrix.mul_assoc _ (X.incl ⊗ₖ _), s2]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix (CodeFamily.Tup (shoreFamily M) sort × strType q (padded [])) _ ℂ) ⊗ₖ X.inclᴴ) *
          ((F ⊗ₖ (1 : Matrix (stringWire d X.word) (stringWire d X.word) ℂ)) * stringCross d X.word W *
            (X.part.P ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ))) *
          (X.incl ⊗ₖ (1 : Matrix (stringWire d W) (stringWire d W) ℂ)) := by
        rw [hSP, hrule]
    _ = _ := by
        simp only [Matrix.mul_assoc]
        rw [s4, ← Matrix.mul_assoc (((1 : Matrix _ _ ℂ) ⊗ₖ X.inclᴴ)), s3]
        simp only [Matrix.mul_assoc]

end Chart

end SymPlGH.Paper.Section15Steps
