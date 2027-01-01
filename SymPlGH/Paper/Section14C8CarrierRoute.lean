module

public import SymPlGH.Paper.Section14C8Carrier

/-!
# The passage of the square classes through a range of the squares, for `C₈`, at the route

Section 14, the worked instance "The matrix `C₈` on two parallel edges", the first row of Table 17: through a range of
the squares at `e_J` the wires `D_{c₁}`, `D_{c₃}` pass by `(2 3)` if `J ∈ {0, 1}` and by `(0 1)` if `J ∈ {2, 3}`.
Here for the formal passage of the class code through a carrier of half-degree one, at every choice of the route
data, for a presentation whose block reads `C₈` in `ℂ`:

* `classRatio_apply`, `rightPowerRightMatrix_apply`: the right passage of the source bundle on a class chart, in the
  Gaussian integers of `uu`;
* `reverseEndFine_apply`: the passage of the fine base path, in those of `reOf`;
* `carryClassPassage_C8`: the class passage of the fused passage of a coarse source path `a → b` with
  `a ≡ b + 2 (mod 4)` and a fine base path `a₀ → b₀` with `a₀ ≡ b₀ + 2 (mod 4)`, odd exponents;
* `carrierClassPassage_C8`: the class passage through the carrier of a label of half-degree one: at the line `J` the
  label `K` goes to `K'` exactly when `K' = passW J K`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.RouteC8

open SymPlGH.TwoSorted SymPlGH.Envelope FieldReaderCycle SymPlGH.CopyPartition Complex SymPlGH.Paper.ExamplesC8
open scoped Matrix Kronecker

local notation "toC" => GaussianInt.toComplex

theorem toC_star (z : GaussianInt) : toC (star z) = star (toC z) := (star_toComplex z).symm

theorem inv_sqrt_two_mul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, LeafF8.sqrt_two_sq]; norm_num

theorem star_inv_sqrt_two : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-! ## Exponents modulo `4` -/

/-- The exponents of an odd pair with `a ≡ b + 2 (mod 4)` are `3, 1` or `1, 3` modulo `4`. -/
theorem odd_pair_mod (a b : ℕ) (hb : b % 2 = 1) (hab : a % 4 = (b + 2) % 4) :
    (a % 4 = 3 ∧ b % 4 = 1) ∨ (a % 4 = 1 ∧ b % 4 = 3) := by
  omega

/-- The tables of an odd pair with `a ≡ b + 2 (mod 4)`. -/
theorem uu_of_pair (a b : ℕ) (hb : b % 2 = 1) (hab : a % 4 = (b + 2) % 4) :
    uu a b = uu31 ∨ uu a b = fun d w l => star (uu31 d w l) := by
  rw [uu_mod]
  rcases odd_pair_mod a b hb hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]; funext d w l; exact uu31_eq d w l
  · right; rw [h1, h2]; funext d w l; exact uu13_eq d w l

/-- `4` divides every period of an entry of `C₈` of order four. -/
theorem four_dvd_of_pow {n : ℕ} (h : c8 0 1 ^ n = 1) : 4 ∣ n := by
  rw [c8_pow_mod] at h
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have key : ∀ r : ℕ, r < 4 → c8 0 1 ^ r = 1 → r = 0 := by decide
  exact Nat.dvd_of_mod_eq_zero (key _ hlt h)

theorem odd_of_coprime4 {n a : ℕ} (h4 : 4 ∣ n) (h : a.Coprime n) : a % 2 = 1 := by
  have h2 : 2 ∣ n := (by norm_num : 2 ∣ 4).trans h4
  rcases Nat.even_or_odd a with ⟨m, hm⟩ | ⟨m, hm⟩
  · exfalso
    have := Nat.Coprime.coprime_dvd_right h2 h
    rw [hm] at this
    have : Nat.gcd (m + m) 2 = 2 := Nat.gcd_eq_right ⟨m, by ring⟩
    omega
  · omega

/-! ## The passages read in the Gaussian integers -/

section Carrier

variable {P : Presentation 8 8} (embed : P.field.K →+* ℂ) (conj : P.field.K →+* P.field.K)
  (compatible : ∀ z, embed (conj z) = star (embed z))
  (hc8 : ∀ x y : Fin 8, embed (P.block x y) = toC (c8 x y))

local notation "rows" => rightPowerConjugateRows (P := P) conj 2
local notation "Fine" => FieldReaderClass rows

include hc8 in
theorem source_apply (k : ℕ) (x y : Fin 8) : leftPowerSourceMatrix embed k x y = toC (c8 x y ^ k) := by
  simp only [leftPowerSourceMatrix, leftPowerRows, Matrix.of_apply, map_pow, hc8]

include hc8 in
/-- The source bundle against the reflected ratio, at the colour `y`. -/
theorem sourceRatio_apply (a b : ℕ) (w l y : Fin 8) :
    ((leftPowerSourceMatrix embed 2)ᴴ *ᵥ poweredRightRatio (leftPowerSourceMatrix embed a)
      (leftPowerSourceMatrix embed b) w l) y =
      toC (∑ x : Fin 8, star (c8 x y ^ 2) * c8 x w ^ a * star (c8 x l ^ b)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, poweredRightRatio, source_apply embed hc8,
    map_sum, map_mul, toC_star, mul_assoc]

include compatible hc8 in
/-- **The source bundle read on the class chart**: `(√2)⁻¹` times the Gaussian integer `uu a b d w l`. -/
theorem classRatio_apply [Fintype Fine] (chart : FieldReaderClassChart conj rows 8) (a b : ℕ) (w l : Fin 8)
    (d : Fine) :
    ((fieldClassInclusion chart embed)ᴴ *ᵥ ((leftPowerSourceMatrix embed 2)ᴴ *ᵥ
      poweredRightRatio (leftPowerSourceMatrix embed a) (leftPowerSourceMatrix embed b) w l)) d =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * toC (uu a b (classNum conj d) w l) := by
  have hw := chart_width_eq_two embed conj compatible hc8 chart
  change ∑ y : Fin 8, (fieldClassInclusion chart embed)ᴴ d y * (_ *ᵥ _) y = _
  simp only [sourceRatio_apply embed hc8, Matrix.conjTranspose_apply, fieldClassInclusion, classDecoder,
    fieldReaderPhase_eq_one embed conj compatible hc8, map_one, mul_one, hw, Nat.cast_ofNat]
  simp only [uu, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : fieldReaderClass rows y = d
  · have h' := (fieldReaderClass_eq_iff_classNum embed conj compatible hc8 y d).mp h
    simp only [h, h', ite_true, star_inv_sqrt_two, map_sum, Finset.mul_sum]
  · have h' : ¬ (y.val : ZMod 4) = classNum conj d := fun e =>
      h ((fieldReaderClass_eq_iff_classNum embed conj compatible hc8 y d).mpr e)
    simp [h, h']

include compatible hc8 in
/-- **The right passage of the source bundle on a class chart, for `C₈`**: at the line of the classes `c`, `c'` the
colour `w` goes to `l` with the coefficient `(1/256) uu_c(w, l) conj(uu_{c'}(w, l))`. -/
theorem rightPowerRightMatrix_apply [Fintype Fine] (chart : FieldReaderClassChart conj rows 8) {period : ℕ}
    (a b : Fin period) (c c' : Fine) (l w : Fin 8) :
    rightPowerRightMatrix embed conj chart a b (c, l) (w, c') =
      (1 / 256 : ℂ) * toC (uu a.val b.val (classNum conj c) w l * star (uu a.val b.val (classNum conj c') w l)) := by
  have hw := chart_width_eq_two embed conj compatible hc8 chart
  show passageBlock (rightPowerRightMatrix embed conj chart a b) l w c c' = _
  rw [rightPowerRightMatrix_block]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    classRatio_apply embed conj compatible hc8 chart, hw, smul_eq_mul, star_mul', star_inv_sqrt_two, map_mul,
    toC_star]
  have h2 := inv_sqrt_two_mul
  push_cast
  linear_combination (((8 : ℂ) ^ 2 * 2)⁻¹ * (toC (uu a.val b.val (classNum conj c) w l) *
    star (toC (uu a.val b.val (classNum conj c') w l)))) * h2

include compatible hc8 in
/-- **The passage of the fine base path, for `C₈`**: `1/65536` times the Gaussian integer `reOf (uu a₀ b₀)`. -/
theorem reverseEndFine_apply [Fintype Fine] (chart : FieldReaderClassChart conj rows 8) {period : ℕ}
    (a b : Fin period) (c c' : Fine) (u u₂ : Fin 8) :
    reverseEndCoarsePassage (rightPowerRightMatrix embed conj chart a b) (c, u) (u₂, c') =
      (1 / 65536 : ℂ) * toC (reOf (uu a.val b.val) (classNum conj c) (classNum conj c') u u₂) := by
  rw [LeafF8.reverseEndCoarsePassage_apply]
  simp only [rightPowerRightMatrix_apply embed conj compatible hc8 chart, reOf, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end Carrier

/-! ## The class passage at the route -/

section Route

open SymPlGH.TwoSorted.FramedProductData

variable {P₀ : Presentation 8 8} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀) {period phasePeriod : ℕ}
  (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour 8 8) D.presentation.field.complexEmbedding)
  (hc8 : ∀ x y : Fin 8, D.presentation.field.complexEmbedding (D.presentation.block x y) = toC (c8 x y))

local notation "read" => D.presentation.field.complexEmbedding
local notation "conj" => rightControl.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

include hc8 in
/-- `4` divides every torsion exponent of the block. -/
theorem four_dvd_of_torsion {n : ℕ} (h : D.presentation.block 0 1 ^ n = 1) : 4 ∣ n := by
  apply four_dvd_of_pow
  apply GaussianInt.toComplex_injective
  have := congrArg read h
  rw [map_pow, hc8, map_one, ← map_pow] at this
  rw [this, map_one]

include hc8 in
/-- **The class passage through a carrier of half-degree one, at `C₈`**, for the fused passage of a coarse source path
`a → b` with `a ≡ b + 2 (mod 4)` and a fine base path `a₀ → b₀` with `a₀ ≡ b₀ + 2 (mod 4)`, all exponents odd: on the
line `J` of the carrier the label `K` goes to `K'` exactly when `K' = passW J K`. -/
theorem carryClassPassage_C8 (positive : 0 < 8)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine coarse : FieldReaderClassChart conj rows 8) [Fintype Fine]
    (a b a₀ b₀ : Fin period) (hb : b.val % 2 = 1) (hab : a.val % 4 = (b.val + 2) % 4)
    (hb₀ : b₀.val % 2 = 1) (hab₀ : a₀.val % 4 = (b₀.val + 2) % 4) (k o n k₂ : Fine) :
    let T := D.rightCarryChartForControl (half := 1) rightControl positive hadamard fine coarse
    rightCarryClassPassage T.neutralChart (rightCarryPassage T.parent (read ∘ T.transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj coarse a b)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj fine a₀ b₀)))) (k, o) (n, k₂) =
      if k = k₂ ∧ classNum conj n = passW (classNum conj k) (classNum conj o) then 1 else 0 := by
  intro T
  have compatible := rightControl.compatible
  have hw := chart_width_eq_two read conj compatible hc8 fine
  have hV : T.neutralChart = phasedClassChart (fieldReaderClass rows) 2 (fun _ => (1 : ℂ)) := by
    show phasedClassChart (fieldReaderClass rows) fine.width (fun _ => (1 : ℂ)) = _
    rw [hw]
  have hparent : ∀ j : Fine, T.parent j = j := by
    intro j
    show fieldReaderClass rows (fieldReaderRepresentative rows j) = _
    exact fieldReaderClass_representative rows j
  have hphase : ∀ j : Fine, read (T.transition j) = 1 := by
    intro j
    show read (fieldReaderPhase conj rows 8 (fieldReaderRepresentative rows j)) = 1
    rw [fieldReaderPhase_eq_one read conj compatible hc8, map_one]
  set U := uu a.val b.val with hU
  set U₀ := uu a₀.val b₀.val with hU₀
  have hA : ∀ (i i₂ : Fin 8), rightCarryPassage T.parent (read ∘ T.transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj coarse a b)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj fine a₀ b₀))) (k, i) (i₂, k₂) =
      (1 / 16777216 : ℂ) * toC (∑ v : Fin 8, U (classNum conj k) i₂ v * star (U (classNum conj k₂) i₂ v) *
        reOf U₀ (classNum conj k) (classNum conj k₂) i v) := by
    intro i i₂
    rw [LeafF8.rightCarryPassage_apply, Function.comp_apply, Function.comp_apply, hphase, hphase, hparent, hparent,
      LeafF8.successiveCarrierPassage_apply]
    simp only [rightPowerRightMatrix_apply read conj compatible hc8 coarse,
      reverseEndFine_apply read conj compatible hc8 fine, map_sum, map_mul, Finset.mul_sum, star_one, one_mul,
      mul_one]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hU, ← hU₀]
    ring
  rw [hV, LeafF8.rightCarryClassPassage_apply]
  simp only [hA, LeafF8.neutralWeight]
  simp only [fieldReaderClass_eq_iff_classNum read conj compatible hc8]
  have term : ∀ i i₂ : Fin 8,
      star (if (i.val : ZMod 4) = classNum conj o then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
        ((1 / 16777216 : ℂ) * toC (∑ v : Fin 8, U (classNum conj k) i₂ v * star (U (classNum conj k₂) i₂ v) *
          reOf U₀ (classNum conj k) (classNum conj k₂) i v)) *
        (if (i₂.val : ZMod 4) = classNum conj n then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) =
      (1 / 33554432 : ℂ) * toC (if (i.val : ZMod 4) = classNum conj o ∧ (i₂.val : ZMod 4) = classNum conj n then
        ∑ v : Fin 8, U (classNum conj k) i₂ v * star (U (classNum conj k₂) i₂ v) *
          reOf U₀ (classNum conj k) (classNum conj k₂) i v else 0) := by
    intro i i₂
    by_cases h1 : (i.val : ZMod 4) = classNum conj o <;> by_cases h2 : (i₂.val : ZMod 4) = classNum conj n <;>
      simp only [h1, h2, and_self, and_true, true_and, and_false, false_and, ite_true, ite_false, star_zero, zero_mul,
        mul_zero, map_zero, star_inv_sqrt_two]
    linear_combination ((1 / 16777216 : ℂ) * toC (∑ v : Fin 8, U (classNum conj k) i₂ v *
      star (U (classNum conj k₂) i₂ v) * reOf U₀ (classNum conj k) (classNum conj k₂) i v)) * inv_sqrt_two_mul
  simp only [term, ← Finset.mul_sum, ← map_sum]
  have key : (∑ i : Fin 8, ∑ i₂ : Fin 8, if (i.val : ZMod 4) = classNum conj o ∧ (i₂.val : ZMod 4) = classNum conj n
      then ∑ v : Fin 8, U (classNum conj k) i₂ v * star (U (classNum conj k₂) i₂ v) *
        reOf U₀ (classNum conj k) (classNum conj k₂) i v else 0) =
      if classNum conj k = classNum conj k₂ ∧ classNum conj n = passW (classNum conj k) (classNum conj o) then
        2 ^ 25 else 0 := by
    have hR : reOf U₀ = re31 ∨ reOf U₀ = re13 := by
      rcases uu_of_pair a₀.val b₀.val hb₀ hab₀ with h | h
      · left; rw [hU₀, h]; funext c c' u u₂; exact re31_eq c c' u u₂
      · right; rw [hU₀, h]; funext c c' u u₂; exact re13_eq c c' u u₂
    have e := fun R => (show classPassOf U R (classNum conj k) (classNum conj k₂) (classNum conj o)
      (classNum conj n) = _ from rfl)
    rcases uu_of_pair a.val b.val hb hab with h | h <;> rcases hR with h' | h' <;>
      rw [← hU] at h <;> rw [h'] <;>
      [have := (classPassOf_eq (classNum conj k) (classNum conj k₂) (classNum conj o) (classNum conj n)).1;
       have := (classPassOf_eq (classNum conj k) (classNum conj k₂) (classNum conj o) (classNum conj n)).2.1;
       have := (classPassOf_eq (classNum conj k) (classNum conj k₂) (classNum conj o) (classNum conj n)).2.2.1;
       have := (classPassOf_eq (classNum conj k) (classNum conj k₂) (classNum conj o) (classNum conj n)).2.2.2] <;>
      rw [h] <;> exact this
  rw [key]
  have hinj := classNum_injective read conj compatible hc8
  by_cases hk : k = k₂
  · subst hk
    by_cases hn : classNum conj n = passW (classNum conj k) (classNum conj o)
    · simp only [hn, and_self, ite_true, map_pow, map_ofNat]; norm_num
    · simp [hn]
  · have : ¬ classNum conj k = classNum conj k₂ := fun e => hk (hinj e)
    simp [hk, this]

omit hc8 in
theorem law_mod4 {n a b c : ℕ} (h4 : 4 ∣ n) (h : a ≡ 2 * c + b [MOD n]) (hc : c = 1) : a % 4 = (b + 2) % 4 := by
  have := h.of_dvd h4
  subst hc
  unfold Nat.ModEq at this
  omega

include hc8 in
/-- **The class passage through a carrier of half-degree one, at `C₈`, at every choice of the carriers** (Table 17,
the row of the ranges of the squares): the passage of the class code through the carrier `W` of the label `tag` of
half-degree one is, on the line `J` of the carrier, the passage of the label `K` to the label `passW J K`: `(2 3)` if
`J ∈ {0, 1}` and `(0 1)` if `J ∈ {2, 3}`, with the coefficient `1`. -/
theorem carrierClassPassage_C8
    (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
      (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin 8 ↪ Fin 8 ⊕ Fin 8) D.presentation.field.complexEmbedding)
    (C : D.RightEntranceCarriers rightControl period phasePeriod) (tag : RightCarryLabel period phasePeriod)
    (hk : tag.power.val = 1) (k o n k₂ : Fine) :
    rightCarryClassPassage (rightControl.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader leftControl tag).chart)
      (C.packetAt leftControl tag).val.right.operator (k, o) (n, k₂) =
      if k = k₂ ∧ classNum conj n = passW (classNum conj k) (classNum conj o) then 1 else 0 := by
  have h4 : 4 ∣ period := four_dvd_of_torsion D hc8 (C.torsion 0 1)
  have h4' : 4 ∣ phasePeriod := four_dvd_of_torsion D hc8 (C.phaseTorsion 0 1)
  have hE : rightControl.hostPacketCut.chartᴴ * (C.originalNeutralCarryReader leftControl tag).chart =
      (D.rightCarryChartForControl (half := tag.power.val) rightControl C.positive C.hadamard C.fine
        (C.coarse tag.power)).neutralChart := by
    rw [C.originalNeutralCarryReader_chart leftControl tag, ← Matrix.mul_assoc]
    change (physicalPinChart (MarkedRectangularOperator.singleHostNumbering (rightCarryColour 8 8)))ᴴ *
      physicalPinChart (MarkedRectangularOperator.singleHostNumbering (rightCarryColour 8 8)) * _ = _
    rw [physicalPinChart_isometry, Matrix.one_mul]
  rw [hE, C.packetAt_rightRead leftControl tag]
  have hab : tag.start.val.val % 4 = (tag.finish.val.val + 2) % 4 := law_mod4 h4 tag.property hk
  have hab₀ : C.baseStart.val.val % 4 = (C.baseFinish.val.val + 2) % 4 := by
    have := C.basePath.of_dvd h4
    unfold Nat.ModEq at this
    omega
  obtain ⟨⟨⟨p, hp⟩, s, f⟩, law⟩ := tag
  simp only at hk
  subst hk
  exact carryClassPassage_C8 D rightControl hc8 C.positive C.hadamard C.fine (C.coarse ⟨1, hp⟩) s.val f.val
    C.baseStart.val C.baseFinish.val (odd_of_coprime4 h4' f.property) hab
    (odd_of_coprime4 h4' C.baseFinish.property) hab₀ k o n k₂

end Route

end SymPlGH.Paper.RouteC8
