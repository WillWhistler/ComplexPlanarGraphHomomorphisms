module

public import SymPlGH.Paper.Section14LeafF8Orbit

/-!
# The carriers of every half-degree, for `F₈` (Section 14)

The carriers of the route come with a half-degree `k`: the carrier `a → b` with `a = 2k + b` reads the coarse classes
of the right colours, those of the rows `y ↦ conj (C(x, y)^{2k})`. For `F₈` the rows are `ζ^{-2kxy}`, the coarse
class of `y` is read by `2k y` in `ℤ/8`, every coarse phase is `1`, and:

* `coarseClass_eq_iff`, `cval`: the coarse class of `y` is determined by `2k y`;
* `rightPowerRightMatrixC_apply`: the right passage of the source bundle on a coarse chart: the colour `w` goes to
  `l` on the line of the coarse class `c` exactly when `a w - b l = 2k c`;
* `carrierClassPassage_general`: the class passage through a carrier of half-degree `k` is the reflection
  `K + K' = 2J` for odd `k` and the exchange `K' = K` for even `k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition Complex SymPlGH.Record.Direct
open scoped Matrix Kronecker

section CoarseClasses

variable {P : Presentation 8 8} (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (fourier : ∀ x y : Fin 8, embed (P.block x y) = e (x.val * y.val)) (c : ℕ)

local notation "rowsC" => rightPowerConjugateRows (P := P) conj c

include compatible fourier in
theorem rowsC_read (y x : Fin 8) : embed (rowsC y x) = e (-((c : ZMod 8) * (x.val * y.val))) := by
  simp only [rightPowerConjugateRows]
  rw [compatible, map_pow, fourier, e_pow, star_e]

include compatible fourier in
/-- **The coarse classes**: two right colours have the same coarse class exactly when `c y = c y'` in `ℤ/8`. -/
theorem coarseClass_eq_iff (y y' : Fin 8) :
    fieldReaderClass rowsC y = fieldReaderClass rowsC y' ↔ (c : ZMod 8) * y.val = c * y'.val := by
  constructor
  · intro h
    have h' : projectiveRay P.field.K (rowsC y) = projectiveRay P.field.K (rowsC y') := congrArg Subtype.val h
    obtain ⟨u, hu⟩ := (projectiveRay_eq_iff P.field.K _ _).mp h'
    have r0 : ∀ z : Fin 8, rowsC z 0 = 1 := fun z => by
      simp only [rightPowerConjugateRows]
      rw [block_zero_left embed fourier, one_pow, map_one]
    have hu0 := congrFun hu 0
    simp only [Pi.smul_apply, r0, Units.smul_def, smul_eq_mul, mul_one] at hu0
    have hu1 := congrFun hu 1
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, hu0, one_mul] at hu1
    have := congrArg embed hu1
    rw [rowsC_read embed conj compatible fourier, rowsC_read embed conj compatible fourier] at this
    have := e_injective this
    simpa using this
  · intro h
    apply Subtype.ext
    apply congrArg (projectiveRay P.field.K)
    funext x
    apply embed.injective
    rw [rowsC_read embed conj compatible fourier, rowsC_read embed conj compatible fourier]
    congr 2
    calc (c : ZMod 8) * (x.val * y.val) = x.val * (c * y.val) := by ring
      _ = x.val * (c * y'.val) := by rw [h]
      _ = c * (x.val * y'.val) := by ring

/-- `2k` times the coarse class, through its representative. -/
def cval (cl : FieldReaderClass rowsC) : ZMod 8 := (c : ZMod 8) * (fieldReaderRepresentative rowsC cl).val

include compatible fourier in
theorem cval_fieldReaderClass (y : Fin 8) : cval conj c (fieldReaderClass rowsC y) = (c : ZMod 8) * y.val :=
  (coarseClass_eq_iff embed conj compatible fourier c _ _).mp (fieldReaderClass_representative rowsC _)

include compatible fourier in
theorem fieldReaderClass_eq_iff_cval (y : Fin 8) (cl : FieldReaderClass rowsC) :
    fieldReaderClass rowsC y = cl ↔ (c : ZMod 8) * y.val = cval conj c cl := by
  constructor
  · rintro rfl; exact (cval_fieldReaderClass embed conj compatible fourier c y).symm
  · intro h
    rw [← fieldReaderClass_representative rowsC cl]
    exact (coarseClass_eq_iff embed conj compatible fourier c _ _).mpr h

include compatible fourier in
theorem cval_injective : Function.Injective (cval (P := P) conj c) := by
  intro cl cl' h
  rw [← fieldReaderClass_representative rowsC cl, ← fieldReaderClass_representative rowsC cl']
  exact (coarseClass_eq_iff embed conj compatible fourier c _ _).mpr h

include compatible fourier in
/-- **Every coarse phase is `1`.** -/
theorem coarsePhase_eq_one (y : Fin 8) : fieldReaderPhase conj rowsC 8 y = 1 := by
  have : CharZero P.field.K := Algebra.charZero_of_charZero ℚ P.field.K
  have same : rowsC (fieldReaderRepresentative rowsC (fieldReaderClass rowsC y)) = rowsC y := by
    have hc := (coarseClass_eq_iff embed conj compatible fourier c _ _).mp
      (fieldReaderClass_representative rowsC (fieldReaderClass rowsC y))
    have := congrArg Subtype.val ((coarseClass_eq_iff embed conj compatible fourier c _ y).mpr hc)
    funext x
    apply embed.injective
    rw [rowsC_read embed conj compatible fourier, rowsC_read embed conj compatible fourier]
    congr 2
    calc (c : ZMod 8) * (x.val * (fieldReaderRepresentative rowsC (fieldReaderClass rowsC y)).val)
        = x.val * (c * (fieldReaderRepresentative rowsC (fieldReaderClass rowsC y)).val) := by ring
      _ = x.val * (c * y.val) := by rw [hc]
      _ = c * (x.val * y.val) := by ring
  unfold fieldReaderPhase
  have regram : fieldReaderGram conj rowsC y (fieldReaderRepresentative rowsC (fieldReaderClass rowsC y)) =
      fieldReaderGram conj rowsC y y := by
    unfold fieldReaderGram; rw [same]
  rw [regram]
  have gram : fieldReaderGram conj rowsC y y = 8 := by
    apply embed.injective
    rw [fieldReaderGram_embed embed conj compatible, map_ofNat]
    have : ∀ x : Fin 8, embed (rowsC y x) * star (embed (rowsC y x)) = 1 := fun x => by
      rw [rowsC_read embed conj compatible fourier, star_e, e_mul_e_neg]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  rw [gram]
  exact div_self (by norm_num)

include fourier in
theorem sourceRatioC_apply (a b : ℕ) (w l y : Fin 8) :
    ((leftPowerSourceMatrix embed c)ᴴ *ᵥ poweredRightRatio (leftPowerSourceMatrix embed a)
      (leftPowerSourceMatrix embed b) w l) y =
      if ((a : ZMod 8) * w.val - b * l.val) = (c : ZMod 8) * y.val then 8 else 0 := by
  have term : ∀ x : Fin 8, (leftPowerSourceMatrix embed c)ᴴ y x *
      poweredRightRatio (leftPowerSourceMatrix embed a) (leftPowerSourceMatrix embed b) w l x =
      e ((((a : ZMod 8) * w.val - b * l.val) - (c : ZMod 8) * y.val) * (x.val : ZMod 8)) := by
    intro x
    simp only [Matrix.conjTranspose_apply, poweredRightRatio, leftPowerSourceMatrix, leftPowerRows,
      Matrix.of_apply, map_pow, fourier, e_pow, star_e, ← e_add]
    congr 1
    push_cast
    ring
  simp only [Matrix.mulVec, dotProduct, term]
  have := sum_e_mul (((a : ZMod 8) * w.val - b * l.val) - (c : ZMod 8) * y.val)
  rw [show (∑ x : Fin 8, e ((((a : ZMod 8) * w.val - b * l.val) - (c : ZMod 8) * y.val) * (x.val : ZMod 8))) =
    ∑ x : ZMod 8, e ((((a : ZMod 8) * w.val - b * l.val) - (c : ZMod 8) * y.val) * x) from
    Fintype.sum_equiv (finCongr rfl) _ _ (fun x => by
      rw [show ((x.val : ℕ) : ZMod 8) = x from ZMod.natCast_zmod_val (n := 8) x]; rfl), this]
  simp only [sub_eq_zero]

theorem sqrt_nat_sq (W : ℕ) : ((Real.sqrt (W : ℝ) : ℝ) : ℂ) * ((Real.sqrt (W : ℝ) : ℝ) : ℂ) = W := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem sqrt_nat_ne (W : ℕ) (h : 0 < W) : ((Real.sqrt (W : ℝ) : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h)).ne'

include compatible fourier in
theorem classRatioC_apply [Fintype (FieldReaderClass rowsC)] (chart : FieldReaderClassChart conj rowsC 8)
    (a b : ℕ) (w l : Fin 8) (d : FieldReaderClass rowsC) :
    ((fieldClassInclusion chart embed)ᴴ *ᵥ ((leftPowerSourceMatrix embed c)ᴴ *ᵥ
      poweredRightRatio (leftPowerSourceMatrix embed a) (leftPowerSourceMatrix embed b) w l)) d =
      if ((a : ZMod 8) * w.val - b * l.val) = cval conj c d then
        8 * ((Real.sqrt (chart.width : ℝ) : ℝ) : ℂ) else 0 := by
  have term : ∀ y : Fin 8, (fieldClassInclusion chart embed)ᴴ d y *
      ((leftPowerSourceMatrix embed c)ᴴ *ᵥ poweredRightRatio (leftPowerSourceMatrix embed a)
        (leftPowerSourceMatrix embed b) w l) y =
      if (fieldReaderClass rowsC y = d ∧ ((a : ZMod 8) * w.val - b * l.val) = cval conj c d) then
        ((Real.sqrt (chart.width : ℝ) : ℝ) : ℂ)⁻¹ * 8 else 0 := by
    intro y
    rw [sourceRatioC_apply embed fourier]
    simp only [Matrix.conjTranspose_apply, fieldClassInclusion, classDecoder,
      coarsePhase_eq_one embed conj compatible fourier c, map_one, mul_one]
    by_cases h1 : fieldReaderClass rowsC y = d
    · have h1' := (fieldReaderClass_eq_iff_cval embed conj compatible fourier c y d).mp h1
      simp only [h1, h1', ite_true, true_and, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      split_ifs <;> simp
    · simp [h1]
  change ∑ y : Fin 8, (fieldClassInclusion chart embed)ᴴ d y * (_ *ᵥ _) y = _
  simp only [term]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases ht : ((a : ZMod 8) * w.val - b * l.val) = cval conj c d
  · have hcard : (Finset.univ.filter fun y : Fin 8 => fieldReaderClass rowsC y = d ∧
        ((a : ZMod 8) * w.val - b * l.val) = cval conj c d).card = chart.width := by
      simp only [ht, and_true]
      rw [← chart.size (fieldReaderRepresentative rowsC d)]
      unfold fieldReaderClassSize
      simp only [fieldReaderClass_representative]
    rw [hcard, if_pos ht]
    have hW := sqrt_nat_sq chart.width
    have hne := sqrt_nat_ne chart.width chart.width_pos
    field_simp
    linear_combination (-1 : ℂ) * hW
  · simp [ht]

include compatible fourier in
/-- **The right passage of the source bundle on a coarse chart, for `F₈`**: at the line of the coarse class `cl`
the colour `w` goes to `l` exactly when `a w - b l = c · cl` in `ℤ/8`. -/
theorem rightPowerRightMatrixC_apply [Fintype (FieldReaderClass rowsC)] (chart : FieldReaderClassChart conj rowsC 8)
    {period : ℕ} (a b : Fin period) (cl cl' : FieldReaderClass rowsC) (l w : Fin 8) :
    rightPowerRightMatrix embed conj chart a b (cl, l) (w, cl') =
      if cl = cl' ∧ ((a.val : ZMod 8) * w.val - b.val * l.val) = cval conj c cl then 1 else 0 := by
  show passageBlock (rightPowerRightMatrix embed conj chart a b) l w cl cl' = _
  rw [rightPowerRightMatrix_block]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    classRatioC_apply embed conj compatible fourier c chart, smul_eq_mul]
  have hW := sqrt_nat_sq chart.width
  have hne := sqrt_nat_ne chart.width chart.width_pos
  have hWne : (chart.width : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr chart.width_pos.ne'
  by_cases hc : ((a.val : ZMod 8) * w.val - b.val * l.val) = cval conj c cl
  · by_cases hcc : cl = cl'
    · subst hcc
      simp only [hc, ite_true, and_self, star_mul', Complex.star_def, Complex.conj_ofReal, map_ofNat]
      push_cast
      field_simp
      linear_combination (1 : ℂ) * hW
    · have : ¬ ((a.val : ZMod 8) * w.val - b.val * l.val) = cval conj c cl' := fun h =>
        hcc (cval_injective embed conj compatible fourier c (hc.symm.trans h))
      simp [this, hcc]
  · simp [hc]

end CoarseClasses

/-! ## The class passage through a carrier of any half-degree -/

/-- **The count of the class passage at half-degree `k`**: for odd `b` and `a = b + t` (`t = 2k`), the colours `i` of
the class `o` and `i₂` of the class `n` with `a i₂ - b i = t K` are two in number if `o + n = 2K` (odd `k`) or `o = n`
(even `k`), and none otherwise. -/
theorem card_class_passage_general (b t : ZMod 8) (hb : b.val % 2 = 1) (ht : t.val % 2 = 0) (o n K : ZMod 4) :
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => (p.1.val : ZMod 4) = o ∧ (p.2.val : ZMod 4) = n ∧
      (b + t) * (p.2.val : ZMod 8) - b * p.1.val = t * (K.val : ZMod 8)).card =
      if (if t.val % 4 = 2 then o + n = 2 * K else o = n) then 2 else 0 := by
  revert b t o n K; decide

theorem two_half_rep (t : ZMod 8) (ht : t.val % 2 = 0) (y : Fin 8) :
    t * (y.val : ZMod 8) = t * (((y.val : ZMod 4).val : ℕ) : ZMod 8) := by
  revert t y; decide

section General

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour 8 8) D.presentation.field.complexEmbedding)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => rightControl.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

include fourier in
theorem successiveCarrierC_apply (half : ℕ)
    [Fintype Fine] [Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) conj (2 * half)))]
    (chart' : FieldReaderClassChart conj rows 8)
    (chart : FieldReaderClassChart conj (rightPowerConjugateRows (P := D.presentation) conj (2 * half)) 8)
    (a b a₀ b₀ : Fin period) (ha₀ : a₀.val % 2 = 1) (hb₀ : b₀.val % 2 = 1)
    (x x₂ : FieldReaderClass (rightPowerConjugateRows (P := D.presentation) conj (2 * half))) (y y₂ : Fine)
    (u u₂ : Fin 8) :
    successiveCarrierPassage (rightPowerRightMatrix read conj chart a b)
      (reverseEndCoarsePassage (rightPowerRightMatrix read conj chart' a₀ b₀)) ((x, y), u) (u₂, (x₂, y₂)) =
      if x = x₂ ∧ y = y₂ ∧ ((a.val : ZMod 8) * u₂.val - b.val * u.val) = cval conj (2 * half) x then 1 else 0 := by
  rw [successiveCarrierPassage_apply]
  simp only [rightPowerRightMatrixC_apply read conj rightControl.compatible fourier (2 * half) chart,
    reverseEndFine_apply read conj rightControl.compatible fourier chart' a₀ b₀ ha₀ hb₀]
  rw [Finset.sum_eq_single u]
  · by_cases h1 : x = x₂ <;> by_cases h2 : y = y₂ <;> simp [h1, h2]
  · intro v _ hv; simp [Ne.symm hv]
  · simp

include fourier in
/-- **The class passage through a carrier of half-degree `k`, at `F₈`**, for the fused passage of the coarse source
path `a → b` with `a = b + 2k` and any fine base path: on the line `J` of the carrier the label `K` goes to `K'`
exactly when `K + K' = 2J` (odd `k`) or `K' = K` (even `k`). -/
theorem carryClassPassage_general (half : ℕ) (positive : 0 < 8)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart conj rows 8)
    (coarse : FieldReaderClassChart conj (rightPowerConjugateRows (P := D.presentation) conj (2 * half)) 8)
    [Fintype Fine] [Fintype (FieldReaderClass (rightPowerConjugateRows (P := D.presentation) conj (2 * half)))]
    (a b a₀ b₀ : Fin period) (hb : b.val % 2 = 1) (hab : (a.val : ZMod 8) = b.val + 2 * half)
    (ha₀ : a₀.val % 2 = 1) (hb₀ : b₀.val % 2 = 1) (k o n k₂ : Fine) :
    let T := D.rightCarryChartForControl (half := half) rightControl positive hadamard fine coarse
    rightCarryClassPassage T.neutralChart (rightCarryPassage T.parent (read ∘ T.transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj coarse a b)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj fine a₀ b₀)))) (k, o) (n, k₂) =
      if k = k₂ ∧ (if half % 2 = 1 then classNum conj o + classNum conj n = 2 * classNum conj k
        else classNum conj o = classNum conj n) then 1 else 0 := by
  intro T
  have compatible := rightControl.compatible
  have hw := chart_width_eq_two read conj compatible fourier fine
  have hV : T.neutralChart = phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) := by
    show phasedClassChart (fieldReaderClass rows) fine.width (fun _ => (1 : ℂ)) = _
    rw [hw]
  set t : ZMod 8 := ((2 * half : ℕ) : ZMod 8) with htdef
  have htv : t.val % 2 = 0 := by rw [htdef, ZMod.val_natCast]; omega
  have hparent : ∀ j : Fine, cval conj (2 * half) (T.parent j) = t * (((classNum conj j).val : ℕ) : ZMod 8) := by
    intro j
    show cval conj (2 * half) (fieldReaderClass _ (fieldReaderRepresentative rows j)) = _
    rw [cval_fieldReaderClass read conj compatible fourier, two_half_rep t htv]
    rfl
  have hphase : ∀ j : Fine, read (T.transition j) = 1 := by
    intro j
    show read (fieldReaderPhase conj (rightPowerConjugateRows (P := D.presentation) conj (2 * half)) 8
      (fieldReaderRepresentative rows j)) = 1
    rw [coarsePhase_eq_one read conj compatible fourier, map_one]
  have hU : ∀ (i i₂ : Fin 8), rightCarryPassage T.parent (read ∘ T.transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj coarse a b)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj fine a₀ b₀))) (k, i) (i₂, k₂) =
      if k = k₂ ∧ ((a.val : ZMod 8) * i₂.val - b.val * i.val) = t * (((classNum conj k).val : ℕ) : ZMod 8)
        then 1 else 0 := by
    intro i i₂
    rw [rightCarryPassage_apply, Function.comp_apply, Function.comp_apply, hphase, hphase,
      successiveCarrierC_apply D rightControl fourier half fine coarse a b a₀ b₀ ha₀ hb₀, hparent]
    by_cases hkk : k = k₂
    · subst hkk; simp
    · simp [hkk]
  rw [hV, rightCarryClassPassage_apply]
  simp only [hU, neutralWeight]
  by_cases hkk : k = k₂
  · subst hkk
    simp only [true_and]
    have term : ∀ i i₂ : Fin 8,
        star (if fieldReaderClass rows i = o then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
          (if ((a.val : ZMod 8) * i₂.val - b.val * i.val) = t * (((classNum conj k).val : ℕ) : ZMod 8)
            then 1 else 0) *
          (if fieldReaderClass rows i₂ = n then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) =
        if ((i.val : ZMod 4) = classNum conj o ∧ (i₂.val : ZMod 4) = classNum conj n ∧
          (((b.val : ℕ) : ZMod 8) + t) * i₂.val - b.val * i.val = t * (((classNum conj k).val : ℕ) : ZMod 8))
          then (1 / 2 : ℂ) else 0 := by
      intro i i₂
      have hab' : ((b.val : ℕ) : ZMod 8) + t = (a.val : ZMod 8) := by rw [hab, htdef]; push_cast; ring
      rw [hab']
      simp only [← fieldReaderClass_eq_iff_classNum read conj compatible fourier]
      by_cases h1 : fieldReaderClass rows i = o <;> by_cases h2 : fieldReaderClass rows i₂ = n <;>
        by_cases h3 : ((a.val : ZMod 8) * i₂.val - b.val * i.val) = t * (((classNum conj k).val : ℕ) : ZMod 8) <;>
        simp only [h1, h2, h3, true_and, false_and, and_false, ite_true, ite_false, star_zero, zero_mul,
          mul_zero, mul_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      field_simp [sqrt_two_ne]
      linear_combination (-1 : ℂ) * sqrt_two_sq
    simp only [term]
    rw [← Fintype.sum_prod_type' (f := fun i i₂ : Fin 8 => if ((i.val : ZMod 4) = classNum conj o ∧
      (i₂.val : ZMod 4) = classNum conj n ∧ (((b.val : ℕ) : ZMod 8) + t) * i₂.val - b.val * i.val =
        t * (((classNum conj k).val : ℕ) : ZMod 8)) then (1 / 2 : ℂ) else 0)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_class_passage_general _ _ (natCast_val_mod_two hb) htv]
    have hmod : (t.val % 4 = 2) ↔ half % 2 = 1 := by
      rw [htdef, ZMod.val_natCast]; omega
    simp only [hmod]
    split_ifs <;> norm_num
  · simp [hkk]

end General

end SymPlGH.Paper.LeafF8
