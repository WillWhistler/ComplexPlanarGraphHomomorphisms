module

public import SymPlGH.Paper.Section14LeafF8Classes
public import SymPlGH.Problem.NativeRight.NativeRightEntranceCarriers
public import SymPlGH.Problem.Original.OriginalRightNeutralCarryReader
public import SymPlGH.Problem.NativePacket.NativePacketHostPayments

/-!
# The passage of the square classes through a range of the squares, for `F₈`

For the Fourier matrix `F₈` the passage `τ^{(a)}` of the wire `D` of the square classes through a range of the
squares `W^{(a)}` is, in the basis of the square classes on both wires (Section 14, the paragraph on `F₈` in the
subsection on the label wires),

  `τ^{(a)}(e_K ⊗ e_J) = e_J ⊗ e_{2J - K}`.

This file proves it for the formal passage of the class code through a carrier of half-degree one, at every choice of
the route data: the class charts, the base path of the carrier and the source path of the carrier enter only
through their laws.

* `rightPowerRightMatrix_apply`: the right passage of the source bundle on the class chart: the colour `w` goes to
  `l` on the line of the class `c` exactly when `a w - b l = 2c` in `ℤ/8`;
* the layers of the passage (`reverseEndCoarsePassage`, `successiveCarrierPassage`, `rightCarryPassage`,
  `rightCarryClassPassage`), each read on such relational passages;
* `carrierClassPassage_F8`: the class passage through the carrier: at the line `J` of the carrier the label `K`
  goes to `K'` exactly when `K + K' = 2J`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LeafF8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition Complex
open scoped Matrix Kronecker

theorem e_pow (k : ZMod 8) (n : ℕ) : e k ^ n = e (n * k) := by
  induction n with
  | zero => simp [e_zero]
  | succ n ih => rw [pow_succ, ih, ← e_add]; congr 1; push_cast; ring

/-- The class count: the colours of the class `m` whose double is `t`. -/
theorem card_class_double (m : ZMod 4) (t : ZMod 8) :
    (Finset.univ.filter fun y : Fin 8 => (y.val : ZMod 4) = m ∧ t = 2 * (y.val : ZMod 8)).card =
      if t = 2 * (m.val : ZMod 8) then 2 else 0 := by
  revert m t; decide

section Carrier

variable {P : Presentation 8 8} (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (fourier : ∀ x y : Fin 8, embed (P.block x y) = e (x.val * y.val))

local notation "rows" => rightPowerConjugateRows (P := P) conj 2
local notation "Fine" => FieldReaderClass rows

/-- Twice the number of a square class, in `ℤ/8`. -/
def twice (c : Fine) : ZMod 8 := 2 * ((classNum conj c).val : ZMod 8)

include fourier in
/-- The source bundle against the reflected ratio: `∑_x conj(C(x,y)²) C(x,w)^a conj(C(x,l)^b) = 8 [a w - b l = 2y]`. -/
theorem sourceRatio_apply (a b : ℕ) (w l y : Fin 8) :
    ((leftPowerSourceMatrix embed 2)ᴴ *ᵥ poweredRightRatio (leftPowerSourceMatrix embed a)
      (leftPowerSourceMatrix embed b) w l) y =
      if ((a : ZMod 8) * w.val - b * l.val) = 2 * y.val then 8 else 0 := by
  have term : ∀ x : Fin 8, (leftPowerSourceMatrix embed 2)ᴴ y x *
      poweredRightRatio (leftPowerSourceMatrix embed a) (leftPowerSourceMatrix embed b) w l x =
      e ((((a : ZMod 8) * w.val - b * l.val) - 2 * y.val) * (x.val : ZMod 8)) := by
    intro x
    simp only [Matrix.conjTranspose_apply, poweredRightRatio, leftPowerSourceMatrix, leftPowerRows,
      Matrix.of_apply, map_pow, fourier, e_pow, star_e, ← e_add]
    congr 1
    push_cast
    ring
  simp only [Matrix.mulVec, dotProduct, term]
  have := sum_e_mul (((a : ZMod 8) * w.val - b * l.val) - 2 * y.val)
  rw [show (∑ x : Fin 8, e ((((a : ZMod 8) * w.val - b * l.val) - 2 * y.val) * (x.val : ZMod 8))) =
    ∑ x : ZMod 8, e ((((a : ZMod 8) * w.val - b * l.val) - 2 * y.val) * x) from
    Fintype.sum_equiv (finCongr rfl) _ _ (fun x => by rw [show ((x.val : ℕ) : ZMod 8) = x from ZMod.natCast_zmod_val (n := 8) x]; rfl), this]
  simp only [sub_eq_zero]

theorem two_mul_val_injective {m m' : ZMod 4} (h : 2 * (m.val : ZMod 8) = 2 * (m'.val : ZMod 8)) : m = m' := by
  revert m m'; decide

include compatible fourier in
theorem twice_injective : Function.Injective (twice (P := P) conj) := fun c c' h =>
  classNum_injective embed conj compatible fourier (two_mul_val_injective h)

theorem sqrt_two_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; positivity

theorem sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

include compatible fourier in
/-- **The source bundle read on the class chart**: `8 √2` at the class whose double is `a w - b l`, zero elsewhere. -/
theorem classRatio_apply [Fintype Fine] (chart : FieldReaderClassChart conj rows 8) (a b : ℕ) (w l : Fin 8)
    (d : Fine) :
    ((fieldClassInclusion chart embed)ᴴ *ᵥ ((leftPowerSourceMatrix embed 2)ᴴ *ᵥ
      poweredRightRatio (leftPowerSourceMatrix embed a) (leftPowerSourceMatrix embed b) w l)) d =
      if ((a : ZMod 8) * w.val - b * l.val) = twice conj d then 8 * ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  have hw := chart_width_eq_two embed conj compatible fourier chart
  have term : ∀ y : Fin 8, (fieldClassInclusion chart embed)ᴴ d y *
      ((leftPowerSourceMatrix embed 2)ᴴ *ᵥ poweredRightRatio (leftPowerSourceMatrix embed a)
        (leftPowerSourceMatrix embed b) w l) y =
      if (y.val : ZMod 4) = classNum conj d ∧ ((a : ZMod 8) * w.val - b * l.val) = 2 * (y.val : ZMod 8) then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 8 else 0 := by
    intro y
    rw [sourceRatio_apply embed fourier]
    simp only [Matrix.conjTranspose_apply, fieldClassInclusion, classDecoder,
      fieldReaderPhase_eq_one embed conj compatible fourier, map_one, mul_one, hw, Nat.cast_ofNat]
    by_cases h1 : fieldReaderClass rows y = d
    · have h1' := (fieldReaderClass_eq_iff_classNum embed conj compatible fourier y d).mp h1
      simp only [h1, h1', if_true, true_and, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      split_ifs <;> simp
    · have h1' : ¬ (y.val : ZMod 4) = classNum conj d := fun h =>
        h1 ((fieldReaderClass_eq_iff_classNum embed conj compatible fourier y d).mpr h)
      simp [h1, h1']
  change ∑ y : Fin 8, (fieldClassInclusion chart embed)ᴴ d y * (_ *ᵥ _) y = _
  simp only [term]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_class_double, nsmul_eq_mul, twice]
  split_ifs
  · push_cast
    field_simp [sqrt_two_ne]
    linear_combination (-1 : ℂ) * sqrt_two_sq
  · simp

include compatible fourier in
/-- **The right passage of the source bundle on a class chart, for `F₈`**: at the line of the class `c` the colour
`w` goes to `l` exactly when `a w - b l = 2c` in `ℤ/8`. -/
theorem rightPowerRightMatrix_apply [Fintype Fine] (chart : FieldReaderClassChart conj rows 8) {period : ℕ}
    (a b : Fin period) (c c' : Fine) (l w : Fin 8) :
    rightPowerRightMatrix embed conj chart a b (c, l) (w, c') =
      if c = c' ∧ ((a.val : ZMod 8) * w.val - b.val * l.val) = twice conj c then 1 else 0 := by
  have hw := chart_width_eq_two embed conj compatible fourier chart
  show passageBlock (rightPowerRightMatrix embed conj chart a b) l w c c' = _
  rw [rightPowerRightMatrix_block]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    classRatio_apply embed conj compatible fourier chart, hw, smul_eq_mul]
  by_cases hc : ((a.val : ZMod 8) * w.val - b.val * l.val) = twice conj c
  · by_cases hcc : c = c'
    · subst hcc
      simp only [hc, ite_true, and_self, star_mul', Complex.star_def, Complex.conj_ofReal, map_ofNat]
      push_cast
      field_simp [sqrt_two_ne]
      linear_combination (1 : ℂ) * sqrt_two_sq
    · have : ¬ ((a.val : ZMod 8) * w.val - b.val * l.val) = twice conj c' := fun h =>
        hcc (twice_injective embed conj compatible fourier (hc.symm.trans h))
      simp [this, hcc]
  · simp [hc]

end Carrier

/-! ## The layers of the passage, entry by entry -/

section Layers

variable {X Y U C J I : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype C] [Fintype J] [Fintype I]
  [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq C] [DecidableEq J] [DecidableEq I]

/-- **Two carriers in succession**: the colour passes the first carrier, then the second. -/
theorem successiveCarrierPassage_apply (left : Matrix (X × U) (U × X) ℂ) (right : Matrix (Y × U) (U × Y) ℂ)
    (x x₂ : X) (y y₂ : Y) (u u₂ : U) :
    successiveCarrierPassage left right ((x, y), u) (u₂, (x₂, y₂)) =
      ∑ v, left (x, v) (u₂, x₂) * right (y, u) (v, y₂) := by
  simp only [successiveCarrierPassage, Matrix.conjTranspose_apply, successiveCablePassage, Matrix.mul_apply,
    passageBlock, star_sum, star_mul', star_star]

/-- **The reverse-end passage on the diagonal**: the colour passes the mate and then the passage itself, on one line. -/
theorem reverseEndCoarsePassage_apply (L : Matrix (C × I) (I × C) ℂ) (c c' : C) (u u₂ : I) :
    reverseEndCoarsePassage L (c, u) (u₂, c') = ∑ v, L (c', u₂) (v, c) * L (c, u) (v, c') := by
  simp only [reverseEndCoarsePassage, restrictProbePassage, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, coordinateCopy, passageBlock]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (c', c')]
  · rw [Finset.sum_eq_single (c, c)]
    · simp only [if_true, reverseEndPassage, successiveCarrierPassage_apply, checkerboardMatePassage,
        Matrix.of_apply, passageBlock]
    · intro p _ hp; simp [hp]
    · simp
  · intro p _ hp; simp [hp]
  · simp

/-- **The fusion of the coarse and the fine label**, read entry by entry. -/
theorem rightCarryPassage_apply (parent : J → C) (phase : J → ℂ) (P : Matrix ((C × J) × I) (I × (C × J)) ℂ)
    (j j₂ : J) (i i₂ : I) :
    rightCarryPassage parent phase P (j, i) (i₂, j₂) =
      phase j * P ((parent j, j), i) (i₂, (parent j₂, j₂)) * star (phase j₂) := by
  simp only [rightCarryPassage, restrictProbePassage, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose, rightCarryFusion, passageBlock]
  rw [Finset.sum_eq_single (parent j₂, j₂)]
  · rw [Finset.sum_eq_single (parent j, j)]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  · intro p _ hp; simp [Ne.symm hp, hp]
  · simp

/-- **The restriction of a passage to the classes**, read entry by entry. -/
theorem rightCarryClassPassage_apply (D : Matrix I J ℂ) (A : Matrix (C × I) (I × C) ℂ) (k k₂ : C) (o n : J) :
    rightCarryClassPassage D A (k, o) (n, k₂) = ∑ i, ∑ i₂, star (D i o) * A (k, i) (i₂, k₂) * D i₂ n := by
  simp only [rightCarryClassPassage, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  calc _ = ∑ x, (∑ x₂, star (D x₂ o) * A (k, x₂) (x, k₂)) * D x n := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
        simp
    _ = _ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]

end Layers

/-! ## The counts behind the formula -/

/-- An odd unit of `ℤ/8` passes the fine base path on one line, without relabelling. -/
theorem card_base_path (a b : ZMod 8) (ha : a.val % 2 = 1) (hb : b.val % 2 = 1) (t : ZMod 8) (u u₂ : Fin 8) :
    (Finset.univ.filter fun v : Fin 8 =>
      a * (v.val : ZMod 8) - b * u₂.val = t ∧ a * (v.val : ZMod 8) - b * u.val = t).card =
      if u = u₂ then 1 else 0 := by
  decide +revert

/-- **The count of the class passage**: for odd `b` and `a = b + 2`, the colours `i` of the class `o` and `i₂` of the
class `n` with `a i₂ - b i = 2k` are two in number if `o + n = 2k`, and none otherwise. -/
theorem card_class_passage (a b : ZMod 8) (hb : b.val % 2 = 1) (hab : a = b + 2) (o n k : ZMod 4) :
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => (p.1.val : ZMod 4) = o ∧ (p.2.val : ZMod 4) = n ∧
      a * (p.2.val : ZMod 8) - b * p.1.val = 2 * (k.val : ZMod 8)).card =
      if o + n = 2 * k then 2 else 0 := by
  subst hab; decide +revert

theorem natCast_val_mod_two {n : ℕ} (h : n % 2 = 1) : ((n : ZMod 8)).val % 2 = 1 := by
  rw [ZMod.val_natCast]; omega

/-! ## The layers at `F₈` -/

section Assembly

variable {P : Presentation 8 8} (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (fourier : ∀ x y : Fin 8, embed (P.block x y) = e (x.val * y.val))

local notation "rows" => rightPowerConjugateRows (P := P) conj 2
local notation "Fine" => FieldReaderClass rows

include compatible fourier in
/-- **The fine base path passes on its line without relabelling**: the reverse-end passage of the right passage of the
fine base path (odd exponents) is the identity on every line. -/
theorem reverseEndFine_apply [Fintype Fine] (chart : FieldReaderClassChart conj rows 8) {period : ℕ}
    (a b : Fin period) (ha : a.val % 2 = 1) (hb : b.val % 2 = 1) (c c' : Fine) (u u₂ : Fin 8) :
    reverseEndCoarsePassage (rightPowerRightMatrix embed conj chart a b) (c, u) (u₂, c') =
      if c = c' ∧ u = u₂ then 1 else 0 := by
  rw [reverseEndCoarsePassage_apply]
  simp only [rightPowerRightMatrix_apply embed conj compatible fourier chart]
  by_cases hcc : c = c'
  · subst hcc
    simp only [true_and, ite_mul, one_mul, zero_mul]
    simp only [← ite_and]
    rw [Finset.sum_boole, card_base_path _ _ (natCast_val_mod_two ha) (natCast_val_mod_two hb)]
    split_ifs <;> simp
  · simp [hcc, Ne.symm hcc]

include compatible fourier in
/-- **The carrier passage before the fusion**: the coarse source path, then the fine base path. -/
theorem successiveCarrier_F8_apply [Fintype Fine] (chart chart' : FieldReaderClassChart conj rows 8) {period : ℕ}
    (a b a₀ b₀ : Fin period) (ha₀ : a₀.val % 2 = 1) (hb₀ : b₀.val % 2 = 1) (x x₂ y y₂ : Fine) (u u₂ : Fin 8) :
    successiveCarrierPassage (rightPowerRightMatrix embed conj chart a b)
      (reverseEndCoarsePassage (rightPowerRightMatrix embed conj chart' a₀ b₀)) ((x, y), u) (u₂, (x₂, y₂)) =
      if x = x₂ ∧ y = y₂ ∧ ((a.val : ZMod 8) * u₂.val - b.val * u.val) = twice conj x then 1 else 0 := by
  rw [successiveCarrierPassage_apply]
  simp only [rightPowerRightMatrix_apply embed conj compatible fourier chart,
    reverseEndFine_apply embed conj compatible fourier chart' a₀ b₀ ha₀ hb₀]
  rw [Finset.sum_eq_single u]
  · by_cases h1 : x = x₂ <;> by_cases h2 : y = y₂ <;> simp [h1, h2]
  · intro v _ hv; simp [Ne.symm hv]
  · simp

omit compatible fourier in
theorem neutralWeight (i : Fin 8) (o : Fine) :
    phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) i o =
      if fieldReaderClass rows i = o then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  simp [phasedClassChart, balancedCopyScale]

end Assembly

section Route

open SymPlGH.TwoSorted.FramedProductData

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour 8 8) D.presentation.field.complexEmbedding)
  (fourier : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = e (x.val * y.val))

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => rightControl.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

include fourier in
/-- **The class passage through a carrier of half-degree one, at `F₈`**, for the fused passage of any coarse source
path `a → b` with `a = b + 2` and any fine base path `a₀ → b₀` (odd exponents): on the line `J` of the carrier the
label `K` goes to `K'` exactly when `K + K' = 2J`. -/
theorem carryClassPassage_F8 (positive : 0 < 8)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine coarse : FieldReaderClassChart conj rows 8) [Fintype Fine]
    (a b a₀ b₀ : Fin period) (hb : b.val % 2 = 1) (hab : (a.val : ZMod 8) = b.val + 2)
    (ha₀ : a₀.val % 2 = 1) (hb₀ : b₀.val % 2 = 1) (k o n k₂ : Fine) :
    let T := D.rightCarryChartForControl (half := 1) rightControl positive hadamard fine coarse
    rightCarryClassPassage T.neutralChart (rightCarryPassage T.parent (read ∘ T.transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj coarse a b)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj fine a₀ b₀)))) (k, o) (n, k₂) =
      if k = k₂ ∧ classNum conj o + classNum conj n = 2 * classNum conj k then 1 else 0 := by
  intro T
  have compatible := rightControl.compatible
  have hw := chart_width_eq_two read conj compatible fourier fine
  have hV : T.neutralChart = phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) := by
    show phasedClassChart (fieldReaderClass rows) fine.width (fun _ => (1 : ℂ)) = _
    rw [hw]
  have hparent : ∀ j : Fine, twice conj (T.parent j) = twice conj j := by
    intro j
    show twice conj (fieldReaderClass rows (fieldReaderRepresentative rows j)) = _
    unfold twice
    rw [classNum_fieldReaderClass read conj compatible fourier]
    rfl
  have hphase : ∀ j : Fine, read (T.transition j) = 1 := by
    intro j
    show read (fieldReaderPhase conj rows 8 (fieldReaderRepresentative rows j)) = 1
    rw [fieldReaderPhase_eq_one read conj compatible fourier, map_one]
  have hU : ∀ (i i₂ : Fin 8), rightCarryPassage T.parent (read ∘ T.transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj coarse a b)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj fine a₀ b₀))) (k, i) (i₂, k₂) =
      if k = k₂ ∧ ((a.val : ZMod 8) * i₂.val - b.val * i.val) = twice conj k then 1 else 0 := by
    intro i i₂
    rw [rightCarryPassage_apply, Function.comp_apply, Function.comp_apply, hphase, hphase,
      successiveCarrier_F8_apply read conj compatible fourier coarse fine a b a₀ b₀ ha₀ hb₀, hparent]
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
          (if ((a.val : ZMod 8) * i₂.val - b.val * i.val) = twice conj k then 1 else 0) *
          (if fieldReaderClass rows i₂ = n then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) =
        if ((i.val : ZMod 4) = classNum conj o ∧ (i₂.val : ZMod 4) = classNum conj n ∧
          ((a.val : ZMod 8) * i₂.val - b.val * i.val) = twice conj k) then (1 / 2 : ℂ) else 0 := by
      intro i i₂
      simp only [← fieldReaderClass_eq_iff_classNum read conj compatible fourier]
      by_cases h1 : fieldReaderClass rows i = o <;> by_cases h2 : fieldReaderClass rows i₂ = n <;>
        by_cases h3 : ((a.val : ZMod 8) * i₂.val - b.val * i.val) = twice conj k <;>
        simp only [h1, h2, h3, true_and, false_and, and_false, ite_true, ite_false, star_zero, zero_mul,
          mul_zero, mul_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      field_simp [sqrt_two_ne]
      linear_combination (-1 : ℂ) * sqrt_two_sq
    simp only [term]
    rw [← Fintype.sum_prod_type' (f := fun i i₂ : Fin 8 => if ((i.val : ZMod 4) = classNum conj o ∧
      (i₂.val : ZMod 4) = classNum conj n ∧ ((a.val : ZMod 8) * i₂.val - b.val * i.val) = twice conj k)
        then (1 / 2 : ℂ) else 0)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    unfold twice
    rw [card_class_passage _ _ (natCast_val_mod_two hb) hab]
    split_ifs <;> norm_num
  · simp [hkk]

omit rightControl in
include fourier in
/-- The period of an entry of `F₈` is a multiple of `8`. -/
theorem eight_dvd_of_torsion {n : ℕ} (h : D.presentation.block 1 1 ^ n = 1) : 8 ∣ n := by
  have := congrArg read h
  rw [map_pow, fourier, map_one] at this
  have h1 : e ((1 : Fin 8).val * (1 : Fin 8).val) = zeta8 := by
    haveI : Fact (1 < 8) := ⟨by norm_num⟩
    simp [e, ZMod.val_one]
  rw [h1] at this
  exact zeta8_primitive.pow_eq_one_iff_dvd n |>.mp this

theorem odd_of_coprime {n a : ℕ} (h8 : 8 ∣ n) (h : a.Coprime n) : a % 2 = 1 := by
  have h2 : 2 ∣ n := (by norm_num : 2 ∣ 8).trans h8
  rcases Nat.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩
  · exfalso
    have := Nat.Coprime.coprime_dvd_right h2 h
    rw [hm] at this
    have : Nat.gcd (m + m) 2 = 2 := Nat.gcd_eq_right ⟨m, by ring⟩
    omega
  · omega

include fourier in
/-- **The class passage through a carrier of half-degree one, at `F₈`, at every choice of the carriers**: the passage
of the class code through the carrier `W` of the label `tag` of half-degree one (the matrix that the passage of every
copy of the class code through the letter of `tag` restricts to) is, on the line `J` of the carrier, the passage of
the label `K` to the label `K'` with `K + K' = 2J`: `τ(e_K ⊗ e_J) = e_J ⊗ e_{2J - K}`. -/
theorem carrierClassPassage_F8
    (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding)
    (C : D.RightEntranceCarriers rightControl period phasePeriod) (tag : RightCarryLabel period phasePeriod)
    (hk : tag.power.val = 1) (k o n k₂ : Fine) :
    rightCarryClassPassage (rightControl.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader leftControl tag).chart)
      (C.packetAt leftControl tag).val.right.operator (k, o) (n, k₂) =
      if k = k₂ ∧ classNum conj o + classNum conj n = 2 * classNum conj k then 1 else 0 := by
  have h8 : 8 ∣ period := eight_dvd_of_torsion D fourier (C.torsion 1 1)
  have h8' : 8 ∣ phasePeriod := eight_dvd_of_torsion D fourier (C.phaseTorsion 1 1)
  have hE : rightControl.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader leftControl tag).chart =
      (D.rightCarryChartForControl (half := tag.power.val) rightControl C.positive C.hadamard C.fine
        (C.coarse tag.power)).neutralChart := by
    rw [C.originalNeutralCarryReader_chart leftControl tag, ← Matrix.mul_assoc]
    change (physicalPinChart (MarkedRectangularOperator.singleHostNumbering (rightCarryColour 8 8)))ᴴ *
      physicalPinChart (MarkedRectangularOperator.singleHostNumbering (rightCarryColour 8 8)) * _ = _
    rw [physicalPinChart_isometry, Matrix.one_mul]
  rw [hE, C.packetAt_rightRead leftControl tag]
  have hab : ((tag.start.val.val : ℕ) : ZMod 8) = (tag.finish.val.val : ℕ) + 2 := by
    have law := (tag.property).of_dvd h8
    rw [hk] at law
    have := (ZMod.natCast_eq_natCast_iff _ _ 8).mpr law
    push_cast at this
    rw [this]; ring
  obtain ⟨⟨⟨p, hp⟩, s, f⟩, law⟩ := tag
  simp only at hk
  subst hk
  exact carryClassPassage_F8 D rightControl fourier C.positive C.hadamard C.fine (C.coarse ⟨1, hp⟩) s.val f.val
    C.baseStart.val C.baseFinish.val (odd_of_coprime h8' f.property) hab
    (odd_of_coprime h8' C.baseStart.property) (odd_of_coprime h8' C.baseFinish.property) k o n k₂

end Route

end SymPlGH.Paper.LeafF8
