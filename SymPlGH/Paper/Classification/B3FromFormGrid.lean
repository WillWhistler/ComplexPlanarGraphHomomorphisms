module

public import SymPlGH.Paper.NormalForm.Defs
public import SymPlGH.Structure.Lift.Copies
public import SymPlGH.Structure.Sheet.Presentation

/-!
# The grid of a table without magnitudes read off a normal form

Lemma 20.6: dividing the colours of a normal form by their magnitudes leaves
the display `λ ∏_j κ_j^{[s_j ≠ s'_j]} H(a, a') θ θ'`. This file reads a grid
presentation off such a display on copies of the colours.

* `FormGrid.rowLevel_eq_of_form`: the level `∑_y |A x y|²` of a row of a
  table in normal form is `ρ_k² C` with `C` independent of the row.
* `FormGrid.base_eq_of_level`: positive rational bases whose squares are the
  ratios of levels are the ratios of magnitudes.
* `FormGrid.copyTable_eq`: the table on copies divided by these bases is the
  display without magnitudes, with scalar `λ ρ_* ρ'_*`.
* `FormGrid.momentLaw_of_signLaw`: copies counted by a function of the
  magnitude satisfy the moment law, with the vectors `b(d)` of the sign law.
* `FormGrid.grid`: the grid presentation of the display without magnitudes,
  with core the Hadamard factor, axes the couplings and words the bit vectors;
  `FormGrid.grid_isOrdinary`, `FormGrid.grid_reduced`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FormGrid

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Structure.Grid
open scoped BigOperators ComplexConjugate Matrix

/-! ### Words and bit vectors -/

theorem if_pos' {α : Type} {c : Prop} [Decidable c] (h : c) {x y : α} :
    (if c then x else y) = x := by simp [h]

theorem if_neg' {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {x y : α} :
    (if c then x else y) = y := by simp [h]

/-- A bit vector as a word. -/
def bitWord {e : ℕ} (s : Fin e → Fin 2) : Fin e → Bool := fun j => decide (s j = 1)

/-- A word as a bit vector. -/
def wordBits {e : ℕ} (w : Fin e → Bool) : Fin e → Fin 2 := fun j => if w j then 1 else 0

theorem bitWord_wordBits {e : ℕ} (w : Fin e → Bool) : bitWord (wordBits w) = w := by
  funext j
  unfold bitWord wordBits
  cases w j <;> decide

theorem wordBits_bitWord {e : ℕ} (s : Fin e → Fin 2) : wordBits (bitWord s) = s := by
  funext j
  have h : ∀ t : Fin 2, (if decide (t = 1) = true then (1 : Fin 2) else 0) = t := by decide
  exact h (s j)

theorem bitWord_eq_iff {e : ℕ} (s : Fin e → Fin 2) (w : Fin e → Bool) :
    bitWord s = w ↔ s = wordBits w := by
  constructor
  · rintro rfl
    exact (wordBits_bitWord s).symm
  · rintro rfl
    exact bitWord_wordBits w

theorem wordBits_false {e : ℕ} : wordBits (fun _ : Fin e => false) = 0 := by
  funext j
  rfl

theorem bitWord_apply_eq_iff {e : ℕ} (s s' : Fin e → Fin 2) (j : Fin e) :
    bitWord s j = bitWord s' j ↔ s j = s' j := by
  have h : ∀ t t' : Fin 2, (decide (t = 1) = decide (t' = 1)) ↔ t = t' := by decide
  exact h (s j) (s' j)

variable (ι : Qbar →+* ℂ)

theorem map_gridFactor {e : ℕ} (κ : Fin e → Qbar) (s s' : Fin e → Fin 2) :
    ι (gridFactor κ s s') = gridFactor (fun j => ι (κ j)) s s' := by
  unfold gridFactor
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem wordFactor_bitWord {e : ℕ} (κ : Fin e → ℂ) (s s' : Fin e → Fin 2) :
    wordFactor κ (bitWord s) (bitWord s') = gridFactor κ s s' := by
  unfold wordFactor gridFactor
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : s j = s' j
  · rw [if_pos' ((bitWord_apply_eq_iff s s' j).2 h), if_pos' h]
  · rw [if_neg' (fun h' => h ((bitWord_apply_eq_iff s s' j).1 h')), if_neg' h]

theorem wordSign_bitWord {e : ℕ} (b : Fin e → Bool) (s : Fin e → Fin 2) :
    wordSign b (bitWord s) = ι (signCharacter b s) := by
  unfold wordSign signCharacter
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : ∀ (bj : Bool) (t : Fin 2), (if bj = true ∧ decide (t = 1) = true then (-1 : ℂ) else 1) =
      ι (spin t ^ (if bj then 1 else 0)) := by
    intro bj t
    cases bj <;> fin_cases t <;> simp [spin]
  exact h (b j) (s j)

/-! ### Roots of unity in `ℂ` -/

theorem conj_eq_inv_of_finOrder {z : ℂ} (h : IsOfFinOrder z) : conj z = z⁻¹ := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hz : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hp hn.ne'
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  simp

theorem norm_eq_one_of_finOrder {z : ℂ} (h : IsOfFinOrder z) : ‖z‖ = 1 := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact Complex.norm_eq_one_of_pow_eq_one hp hn.ne'

theorem map_isOfFinOrder {z : Qbar} (h : IsOfFinOrder z) : IsOfFinOrder (ι z) := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hp, map_one]⟩

theorem hadamard_map {n : ℕ} {H : Matrix (Fin n) (Fin n) Qbar} (hH : IsRootHadamard H) :
    H.map ι * (H.map ι)ᴴ = (Fintype.card (Fin n) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.card_fin]
  have each : ∀ c, ι (H a c) * star (ι (H b c)) = ι (H a c * (H b c)⁻¹) := by
    intro c
    rw [Complex.star_def, conj_eq_inv_of_finOrder (map_isOfFinOrder ι (hH.1 b c)), map_mul,
      map_inv₀]
  simp only [each]
  rw [← map_sum, hH.2 a b]
  split_ifs <;> simp

/-! ### Levels of a table in normal form -/

theorem sum_gridNorm {e : ℕ} (c : Fin e → ℝ) (s : Fin e → Fin 2) :
    ∑ s' : Fin e → Fin 2, ∏ j, (if s j = s' j then 1 else c j) = ∏ j, (1 + c j) := by
  classical
  rw [← Fintype.prod_sum (fun j (t : Fin 2) => if s j = t then (1 : ℝ) else c j)]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  have h : ∀ t : Fin 2, ((if t = 0 then (1 : ℝ) else c j) + if t = 1 then 1 else c j) =
      1 + c j := by
    intro t
    fin_cases t <;> simp [add_comm]
  exact h (s j)

theorem normSq_gridFactor {e : ℕ} (κ : Fin e → ℂ) (s s' : Fin e → Fin 2) :
    Complex.normSq (gridFactor κ s s') = ∏ j, (if s j = s' j then 1 else Complex.normSq (κ j)) := by
  unfold gridFactor
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **The level of a row of a table in normal form.** -/
theorem rowLevel_eq_of_form {l r e n tL tR : ℕ} (A : Fin l → Fin r → ℂ)
    (colL : Fin l ≃ (Fin e → Fin 2) × Fin n × Fin tL)
    (colR : Fin r ≃ (Fin e → Fin 2) × Fin n × Fin tR) (lam : ℂ) (κ : Fin e → ℂ)
    (Hc : Fin n → Fin n → ℂ) (hH : ∀ a b, ‖Hc a b‖ = 1) (rL : Fin tL → ℝ) (rR : Fin tR → ℝ)
    (θL : (Fin e → Fin 2) → Fin n → Fin tL → ℂ) (θR : (Fin e → Fin 2) → Fin n → Fin tR → ℂ)
    (hθL : ∀ s a k, ‖θL s a k‖ = 1) (hθR : ∀ s a k, ‖θR s a k‖ = 1)
    (hA : ∀ s a k s' a' k', A (colL.symm (s, a, k)) (colR.symm (s', a', k')) =
      lam * gridFactor κ s s' * Hc a a' * (rL k : ℂ) * (rR k' : ℂ) * θL s a k * θR s' a' k')
    (x : Fin l) :
    rowLevel A x = rL (colL x).2.2 ^ 2 *
      (Complex.normSq lam * (∏ j, (1 + Complex.normSq (κ j))) * n * ∑ k', rR k' ^ 2) := by
  unfold rowLevel
  rw [← colR.symm.sum_comp]
  have term : ∀ p : (Fin e → Fin 2) × Fin n × Fin tR,
      Complex.normSq (A x (colR.symm p)) =
        (rL (colL x).2.2 ^ 2 * Complex.normSq lam) *
          (∏ j, (if (colL x).1 j = p.1 j then 1 else Complex.normSq (κ j))) * rR p.2.2 ^ 2 := by
    rintro ⟨s', a', k'⟩
    have h := hA (colL x).1 (colL x).2.1 (colL x).2.2 s' a' k'
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at h
    rw [h]
    simp only [map_mul, normSq_gridFactor, Complex.normSq_ofReal]
    have h1 : Complex.normSq (Hc (colL x).2.1 a') = 1 := by
      rw [Complex.normSq_eq_norm_sq, hH]; norm_num
    have h2 : Complex.normSq (θL (colL x).1 (colL x).2.1 (colL x).2.2) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hθL]; norm_num
    have h3 : Complex.normSq (θR s' a' k') = 1 := by
      rw [Complex.normSq_eq_norm_sq, hθR]; norm_num
    rw [h1, h2, h3]
    ring
  simp only [term, Fintype.sum_prod_type]
  have inner : ∀ s' : Fin e → Fin 2, (∑ a' : Fin n, ∑ k' : Fin tR,
      (rL (colL x).2.2 ^ 2 * Complex.normSq lam) *
        (∏ j, (if (colL x).1 j = s' j then 1 else Complex.normSq (κ j))) * rR k' ^ 2) =
      (n : ℝ) * ((rL (colL x).2.2 ^ 2 * Complex.normSq lam) *
        (∏ j, (if (colL x).1 j = s' j then 1 else Complex.normSq (κ j)))) * ∑ k', rR k' ^ 2 := by
    intro s'
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl fun s' _ => inner s', ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_gridNorm]
  ring

/-- Positive rational bases whose squares are the ratios of levels are the
ratios of magnitudes. -/
theorem base_eq_of_level {l : ℕ} (base L : Fin l → ℚ) (xs : Fin l) (hb : ∀ x, 0 < base x)
    (hL0 : ∀ x, 0 < L x) (hbase : ∀ x, base x ^ 2 = L x / L xs) (ρ : Fin l → ℝ)
    (hρ : ∀ x, 0 < ρ x) (C : ℝ) (hL : ∀ x, (L x : ℝ) = ρ x ^ 2 * C) (x : Fin l) :
    (base x : ℝ) = ρ x / ρ xs := by
  have hC : 0 < C := by
    have h := hL xs
    have pos : (0 : ℝ) < L xs := by exact_mod_cast hL0 xs
    rw [h] at pos
    exact pos_of_mul_pos_right pos (sq_nonneg _)
  have sq : (base x : ℝ) ^ 2 = (ρ x / ρ xs) ^ 2 := by
    have h := congrArg (fun z : ℚ => (z : ℝ)) (hbase x)
    simp only [Rat.cast_pow, Rat.cast_div] at h
    rw [h, hL, hL, div_pow]
    have : ρ xs ^ 2 ≠ 0 := pow_ne_zero 2 (hρ xs).ne'
    field_simp
  exact (pow_left_inj₀ (by exact_mod_cast (hb x).le) (div_pos (hρ x) (hρ xs)).le
    two_ne_zero).mp sq

/-- **The table on copies divided by the bases** is the display without
magnitudes (Lemma 20.6). -/
theorem copyTable_eq {l r mL mR : ℕ} (A : Fin l → Fin r → ℂ) (EL : Fin mL → Fin l)
    (ER : Fin mR → Fin r) (baseL : Fin l → ℚ) (baseR : Fin r → ℚ) (lam : ℂ)
    (Z : Fin l → Fin r → ℂ) (rL : Fin l → ℝ) (rR : Fin r → ℝ) (cL cR : ℝ)
    (hrL : ∀ x, 0 < rL x) (hrR : ∀ y, 0 < rR y) (hc_l : 0 < cL) (hcR : 0 < cR)
    (hA : ∀ x y, A x y = lam * Z x y * (rL x : ℂ) * (rR y : ℂ))
    (hbL : ∀ x, (baseL x : ℝ) = rL x / cL) (hbR : ∀ y, (baseR y : ℝ) = rR y / cR)
    (i : Fin mL) (j : Fin mR) :
    copyTable A EL ER (fun x => ((baseL x : ℚ) : ℂ)⁻¹) (fun y => ((baseR y : ℚ) : ℂ)⁻¹) i j =
      (lam * (cL : ℂ) * (cR : ℂ)) * Z (EL i) (ER j) := by
  show A (EL i) (ER j) * ((baseL (EL i) : ℚ) : ℂ)⁻¹ * ((baseR (ER j) : ℚ) : ℂ)⁻¹ = _
  have e1 : ((baseL (EL i) : ℚ) : ℂ) = ((rL (EL i) / cL : ℝ) : ℂ) := by
    rw [← hbL]; push_cast; rfl
  have e2 : ((baseR (ER j) : ℚ) : ℂ) = ((rR (ER j) / cR : ℝ) : ℂ) := by
    rw [← hbR]; push_cast; rfl
  rw [e1, e2, hA]
  have n1 : (rL (EL i) : ℂ) ≠ 0 := by exact_mod_cast (hrL _).ne'
  have n2 : (rR (ER j) : ℂ) ≠ 0 := by exact_mod_cast (hrR _).ne'
  have n3 : (cL : ℂ) ≠ 0 := by exact_mod_cast hc_l.ne'
  have n4 : (cR : ℂ) ≠ 0 := by exact_mod_cast hcR.ne'
  push_cast
  field_simp

/-! ### The moment law from the sign law -/

open Classical in
/-- The phase sums with multiplicities `μ`. -/
def weightedSum {e n t : ℕ} (phase : (Fin e → Fin 2) → Fin n → Fin t → Qbar) (μ : Fin t → ℕ)
    (s : Fin e → Fin 2) (a : Fin n) (d : ℕ) : Qbar :=
  ∑ k, (μ k : Qbar) * phase s a k ^ d

open Classical in
/-- With multiplicities constant on the magnitude fibres, the sign law passes to
the phase sums with multiplicities, with the same vectors `b(d)`. -/
theorem weightedSum_sign {e n t : ℕ} (phase : (Fin e → Fin 2) → Fin n → Fin t → Qbar)
    (magnitude : Fin t → Qbar) (μ : Fin t → ℕ)
    (hμ : ∀ k k', magnitude k = magnitude k' → μ k = μ k') (d : ℕ) (b : Fin e → Bool)
    (hb : ∀ s a, phaseProfile phase magnitude s a d =
      signCharacter (K := Qbar) b s • phaseProfile phase magnitude 0 a d)
    (s : Fin e → Fin 2) (a : Fin n) :
    weightedSum phase μ s a d = signCharacter b s * weightedSum phase μ 0 a d := by
  unfold weightedSum
  have maps : ∀ k ∈ (Finset.univ : Finset (Fin t)), magnitude k ∈ Finset.univ.image magnitude :=
    fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rw [← Finset.sum_fiberwise_of_maps_to maps, ← Finset.sum_fiberwise_of_maps_to maps,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨k0, -, h0⟩ := Finset.mem_image.mp hρ
  have inner : ∀ s' : Fin e → Fin 2,
      ∑ k ∈ Finset.univ.filter (fun k => magnitude k = ρ), (μ k : Qbar) * phase s' a k ^ d =
        (μ k0 : Qbar) * phaseProfile phase magnitude s' a d ρ := by
    intro s'
    unfold phaseProfile
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hμ k k0 ((Finset.mem_filter.mp hk).2.trans h0.symm)]
  rw [inner, inner, hb s a, Pi.smul_apply, smul_eq_mul]
  ring

/-- The number of copies of a colour, read through the colour of the form. -/
theorem sum_copies {l m : ℕ} (E : Fin m → Fin l) (g : Fin l → ℂ) :
    ∑ i, g (E i) = ∑ x, ((Finset.univ.filter fun i => E i = x).card : ℂ) * g x := by
  rw [← Finset.sum_fiberwise Finset.univ E (fun i => g (E i))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g x) (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul]

theorem labelMoment_eq {l m e n t : ℕ} (col : Fin l ≃ (Fin e → Fin 2) × Fin n × Fin t)
    (E : Fin m → Fin l) (phase : (Fin e → Fin 2) → Fin n → Fin t → Qbar) (μ : Fin t → ℕ)
    (hcard : ∀ x, (Finset.univ.filter fun i => E i = x).card = μ (col x).2.2)
    (a : Fin n) (w : Fin e → Bool) (d : ℕ) :
    labelMoment (fun i => (col (E i)).2.1) (fun i => bitWord (col (E i)).1)
        (fun i => ι (phase (col (E i)).1 (col (E i)).2.1 (col (E i)).2.2)) a w d =
      ι (weightedSum phase μ (wordBits w) a d) := by
  classical
  let g : Fin l → ℂ := fun x => if (col x).2.1 = a ∧ bitWord (col x).1 = w then
    ι (phase (col x).1 (col x).2.1 (col x).2.2) ^ d else 0
  have h1 : labelMoment (fun i => (col (E i)).2.1) (fun i => bitWord (col (E i)).1)
      (fun i => ι (phase (col (E i)).1 (col (E i)).2.1 (col (E i)).2.2)) a w d =
        ∑ i, g (E i) := by
    unfold labelMoment
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g]
  rw [h1, sum_copies]
  simp only [hcard]
  let f : (Fin e → Fin 2) × Fin n × Fin t → ℂ := fun p => (μ p.2.2 : ℂ) *
    if p.2.1 = a ∧ bitWord p.1 = w then ι (phase p.1 p.2.1 p.2.2) ^ d else 0
  have h2 : ∑ x, (μ (col x).2.2 : ℂ) * g x = ∑ p, f p := col.sum_comp f
  rw [h2]
  simp only [f, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (wordBits w)]
  · rw [Finset.sum_eq_single a]
    · unfold weightedSum
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [if_pos' ⟨rfl, bitWord_wordBits w⟩, map_mul, map_natCast, map_pow]
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg' (fun h => ha' h.1), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · intro s _ hs
    refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg' (fun h => hs ((bitWord_eq_iff s w).1 h.2)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The moment law of copies of a form**: copies counted by a function of
the magnitude satisfy the moment law on their shore, with the vectors `b(d)`
of the sign law. -/
theorem momentLaw_of_signLaw {l m e n t : ℕ} (col : Fin l ≃ (Fin e → Fin 2) × Fin n × Fin t)
    (E : Fin m → Fin l) (phase : (Fin e → Fin 2) → Fin n → Fin t → Qbar)
    (magnitude : Fin t → Qbar) (sign : SignLaw phase magnitude) (μ : Fin t → ℕ)
    (hμ : ∀ k k', magnitude k = magnitude k' → μ k = μ k')
    (hcard : ∀ x, (Finset.univ.filter fun i => E i = x).card = μ (col x).2.2) :
    MomentLaw (fun i => (col (E i)).2.1) (fun i => bitWord (col (E i)).1)
      (fun i => ι (phase (col (E i)).1 (col (E i)).2.1 (col (E i)).2.2)) := by
  intro d
  obtain ⟨b, hb⟩ := sign d
  refine ⟨b, fun a w => ?_⟩
  rw [labelMoment_eq ι col E phase μ hcard, labelMoment_eq ι col E phase μ hcard,
    weightedSum_sign phase magnitude μ hμ d b hb, wordBits_false, map_mul, mul_comm]
  congr 1
  rw [← wordSign_bitWord ι b (wordBits w), bitWord_wordBits]

/-! ### The grid presentation -/

variable {l r mL mR e n tL tR : ℕ}

/-- **The grid presentation of the display without magnitudes.** The core
labels are the indices, with core the Hadamard factor; the axes are the bits,
with parameters the couplings; the word of a copy is the bit vector and its
gauge the phase of its colour. -/
def grid (T : Fin mL → Fin mR → ℂ)
    (colL : Fin l ≃ (Fin e → Fin 2) × Fin n × Fin tL)
    (colR : Fin r ≃ (Fin e → Fin 2) × Fin n × Fin tR) (htL : 0 < tL) (htR : 0 < tR)
    (EL : Fin mL → Fin l) (ER : Fin mR → Fin r)
    (ontoL : Function.Surjective EL) (ontoR : Function.Surjective ER)
    (phL : (Fin e → Fin 2) → Fin n → Fin tL → Qbar) (phR : (Fin e → Fin 2) → Fin n → Fin tR → Qbar)
    (phL_root : ∀ s a k, IsOfFinOrder (phL s a k)) (phR_root : ∀ s a k, IsOfFinOrder (phR s a k))
    (H : Matrix (Fin n) (Fin n) Qbar) (hH : IsRootHadamard H)
    (κ : Fin e → Qbar) (hκ0 : ∀ j, κ j ≠ 0) (hκ4 : ∀ j, κ j ^ 4 ≠ 1)
    (c : ℂ) (hc : c ≠ 0)
    (hT : ∀ i j, T i j = c * ι (gridFactor κ (colL (EL i)).1 (colR (ER j)).1 *
      H (colL (EL i)).2.1 (colR (ER j)).2.1 *
      phL (colL (EL i)).1 (colL (EL i)).2.1 (colL (EL i)).2.2 *
      phR (colR (ER j)).1 (colR (ER j)).2.1 (colR (ER j)).2.2))
    (momL : MomentLaw (fun i => (colL (EL i)).2.1) (fun i => bitWord (colL (EL i)).1)
      (fun i => ι (phL (colL (EL i)).1 (colL (EL i)).2.1 (colL (EL i)).2.2)))
    (momR : MomentLaw (fun j => (colR (ER j)).2.1) (fun j => bitWord (colR (ER j)).1)
      (fun j => ι (phR (colR (ER j)).1 (colR (ER j)).2.1 (colR (ER j)).2.2))) :
    GridPresentation T where
  Core := Fin n
  Axis := Fin e
  leftCore i := (colL (EL i)).2.1
  leftWord i := bitWord (colL (EL i)).1
  rightCore j := (colR (ER j)).2.1
  rightWord j := bitWord (colR (ER j)).1
  left_onto a w := by
    obtain ⟨i, hi⟩ := ontoL (colL.symm (wordBits w, a, ⟨0, htL⟩))
    exact ⟨i, by rw [hi]; simp, by rw [hi]; simp [bitWord_wordBits]⟩
  right_onto b u := by
    obtain ⟨j, hj⟩ := ontoR (colR.symm (wordBits u, b, ⟨0, htR⟩))
    exact ⟨j, by rw [hj]; simp, by rw [hj]; simp [bitWord_wordBits]⟩
  scale := c
  scale_ne_zero := hc
  leftPhase i := ι (phL (colL (EL i)).1 (colL (EL i)).2.1 (colL (EL i)).2.2)
  rightPhase j := ι (phR (colR (ER j)).1 (colR (ER j)).2.1 (colR (ER j)).2.2)
  leftPhase_torsion i := map_isOfFinOrder ι (phL_root _ _ _)
  rightPhase_torsion j := map_isOfFinOrder ι (phR_root _ _ _)
  core := H.map ι
  core_torsion a b := map_isOfFinOrder ι (hH.1 a b)
  hadamard := hadamard_map ι hH
  axis j := ι (κ j)
  axis_ne_zero j := (map_ne_zero ι).mpr (hκ0 j)
  axis_ne_one j := fun h => hκ4 j (ι.injective (by rw [map_pow, h, map_one, one_pow]))
  axis_ne_neg_one j := fun h => hκ4 j (ι.injective (by rw [map_pow, h, map_one]; norm_num))
  entry i j := by
    rw [hT, wordFactor_bitWord, ← map_gridFactor]
    simp only [Matrix.map_apply, map_mul]
    ring
  leftMoment := momL
  rightMoment := momR

/-- The grid presentation has no parameter `±i`. -/
theorem grid_reduced (T : Fin mL → Fin mR → ℂ)
    (colL : Fin l ≃ (Fin e → Fin 2) × Fin n × Fin tL)
    (colR : Fin r ≃ (Fin e → Fin 2) × Fin n × Fin tR) (htL : 0 < tL) (htR : 0 < tR)
    (EL : Fin mL → Fin l) (ER : Fin mR → Fin r)
    (ontoL : Function.Surjective EL) (ontoR : Function.Surjective ER)
    (phL : (Fin e → Fin 2) → Fin n → Fin tL → Qbar) (phR : (Fin e → Fin 2) → Fin n → Fin tR → Qbar)
    (phL_root : ∀ s a k, IsOfFinOrder (phL s a k)) (phR_root : ∀ s a k, IsOfFinOrder (phR s a k))
    (H : Matrix (Fin n) (Fin n) Qbar) (hH : IsRootHadamard H)
    (κ : Fin e → Qbar) (hκ0 : ∀ j, κ j ≠ 0) (hκ4 : ∀ j, κ j ^ 4 ≠ 1)
    (c : ℂ) (hc : c ≠ 0)
    (hT : ∀ i j, T i j = c * ι (gridFactor κ (colL (EL i)).1 (colR (ER j)).1 *
      H (colL (EL i)).2.1 (colR (ER j)).2.1 *
      phL (colL (EL i)).1 (colL (EL i)).2.1 (colL (EL i)).2.2 *
      phR (colR (ER j)).1 (colR (ER j)).2.1 (colR (ER j)).2.2))
    (momL : MomentLaw (fun i => (colL (EL i)).2.1) (fun i => bitWord (colL (EL i)).1)
      (fun i => ι (phL (colL (EL i)).1 (colL (EL i)).2.1 (colL (EL i)).2.2)))
    (momR : MomentLaw (fun j => (colR (ER j)).2.1) (fun j => bitWord (colR (ER j)).1)
      (fun j => ι (phR (colR (ER j)).1 (colR (ER j)).2.1 (colR (ER j)).2.2))) :
    (grid ι T colL colR htL htR EL ER ontoL ontoR phL phR phL_root phR_root H hH κ hκ0 hκ4 c hc
      hT momL momR).Reduced := by
  intro j
  have i4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  constructor
  · intro h
    exact hκ4 j (ι.injective (by
      change ι (κ j) = Complex.I at h
      rw [map_pow, h, map_one, i4]))
  · intro h
    exact hκ4 j (ι.injective (by
      change ι (κ j) = -Complex.I at h
      rw [map_pow, h, map_one, neg_pow, i4]; norm_num))

/-- On one set of colours with one colouring, copies and phases, and a
symmetric Hadamard factor, the grid presentation is ordinary. -/
theorem grid_isOrdinary {q m : ℕ} (T : Fin m → Fin m → ℂ)
    (col : Fin q ≃ (Fin e → Fin 2) × Fin n × Fin tL) (ht : 0 < tL)
    (E : Fin m → Fin q) (onto : Function.Surjective E)
    (ph : (Fin e → Fin 2) → Fin n → Fin tL → Qbar)
    (ph_root : ∀ s a k, IsOfFinOrder (ph s a k))
    (H : Matrix (Fin n) (Fin n) Qbar) (hH : IsRootHadamard H) (hsymm : ∀ a b, H a b = H b a)
    (κ : Fin e → Qbar) (hκ0 : ∀ j, κ j ≠ 0) (hκ4 : ∀ j, κ j ^ 4 ≠ 1)
    (c : ℂ) (hc : c ≠ 0)
    (hT : ∀ i j, T i j = c * ι (gridFactor κ (col (E i)).1 (col (E j)).1 *
      H (col (E i)).2.1 (col (E j)).2.1 *
      ph (col (E i)).1 (col (E i)).2.1 (col (E i)).2.2 *
      ph (col (E j)).1 (col (E j)).2.1 (col (E j)).2.2))
    (mom : MomentLaw (fun i => (col (E i)).2.1) (fun i => bitWord (col (E i)).1)
      (fun i => ι (ph (col (E i)).1 (col (E i)).2.1 (col (E i)).2.2))) :
    (grid ι T col col ht ht E E onto onto ph ph ph_root ph_root H hH κ hκ0 hκ4 c hc
      hT mom mom).IsOrdinary := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  ext a b
  exact congrArg ι (hsymm b a)

end SymPlGH.Paper.FormGrid

end
