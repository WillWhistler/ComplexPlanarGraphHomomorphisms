module

public import SymPlGH.Decision.Even.Open.Corners

/-!
# Opposite squares of COPY products

Lemma 14.7: decoder equations are closed under COPY product; for the opposite equation the opposite physical
wire is passed across the two inputs in sequence and their outputs are multiplied, using the COPY square of
the crossing between the two physical wires, which the certificate checks.

The COPY squares of the crossing `s_1` of a Hadamard matrix (Lemma 14.7, by multiplication of the
blocks of its magic arrays) are the chain identities `crossing_chainR` and `crossing_chainL`; its counit
flips are `crossing_counitR` and `crossing_counitL`. With them the opposite squares of decoders of either
shore are closed under COPY product (`oppSquareR_append`, `oppSquareL_append`), the empty product having
both (`oppSquareR_nil`, `oppSquareL_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition Matrix
open scoped BigOperators

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard)

/-- The crossing entry at in-range indices is `n⁻¹ H_db H̄_ab H̄_dc H_ac`. -/
theorem crossingEntry_fin (a b c d : Fin n) :
    crossingEntry H a.val b.val c.val d.val =
      (n : ℂ)⁻¹ * H d b * star (H a b) * star (H d c) * H a c := by
  simp only [crossingEntry, natEntry_fin]

/-- If `Fin n` is inhabited, `n` is nonzero in `ℂ`. -/
theorem natCast_ne_zero_of_fin (a : Fin n) : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos a).ne'

include hH in
/-- **The COPY square of the crossing on the strand `A_L`** (Theorem 42.1, test 2), in the form used by
the opposite square of a decoder of `A_R`. -/
theorem crossing_chainR (a y y' c f : Fin n) :
    ∑ k : Fin n, star (crossingEntry H a.val y.val c.val k.val) * star (crossingEntry H k.val y'.val c.val f.val) =
      if y = y' then star (crossingEntry H a.val y.val c.val f.val) else 0 := by
  have hn := natCast_ne_zero_of_fin a
  have term : ∀ k : Fin n, star (crossingEntry H a.val y.val c.val k.val) *
      star (crossingEntry H k.val y'.val c.val f.val) =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H a y * star (H a c) * star (H f y') * H f c) * (star (H k y) * H k y') := by
    intro k
    rw [crossingEntry_fin, crossingEntry_fin]
    simp only [star_mul, star_star, star_inv₀, star_natCast]
    linear_combination ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * H a y * star (H a c) * star (H f y') * H f c *
      (star (H k y) * H k y')) * had_unit hH k c
  rw [Finset.sum_congr rfl fun k _ => term k, ← Finset.mul_sum, had_col hH]
  by_cases h : y = y'
  · simp only [h, ↓reduceIte]
    rw [crossingEntry_fin]
    simp only [star_mul, star_star, star_inv₀, star_natCast]
    field_simp
  · simp only [h, ↓reduceIte, mul_zero]

include hH in
/-- The counit flip of the crossing on the strand `A_R` (Theorem 42.1, test 2: unit flips). -/
theorem crossing_counitR (a c f : Fin n) :
    ∑ z : Fin n, star (crossingEntry H a.val z.val c.val f.val) = if f = a then 1 else 0 := by
  have hn := natCast_ne_zero_of_fin a
  have term : ∀ z : Fin n, star (crossingEntry H a.val z.val c.val f.val) =
      ((n : ℂ)⁻¹ * H f c * star (H a c)) * (H a z * star (H f z)) := by
    intro z
    rw [crossingEntry_fin]
    simp only [star_mul, star_star, star_inv₀, star_natCast]
    ring
  rw [Finset.sum_congr rfl fun z _ => term z, ← Finset.mul_sum, had_row hH]
  by_cases h : f = a
  · simp only [h, ↓reduceIte]
    field_simp
    linear_combination had_unit hH a c
  · have h' : ¬ a = f := fun e => h e.symm
    simp only [h, h', ↓reduceIte, mul_zero]

include hH in
/-- **The COPY square of the crossing on the strand `A_R`** (Theorem 42.1, test 2), in the form used by
the opposite square of a decoder of `A_L`. -/
theorem crossing_chainL (f y c x₁ x₂ : Fin n) :
    ∑ k : Fin n, crossingEntry H f.val k.val y.val x₁.val * crossingEntry H f.val c.val k.val x₂.val =
      if x₁ = x₂ then crossingEntry H f.val c.val y.val x₁.val else 0 := by
  have hn := natCast_ne_zero_of_fin f
  have term : ∀ k : Fin n, crossingEntry H f.val k.val y.val x₁.val * crossingEntry H f.val c.val k.val x₂.val =
      ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * star (H x₁ y) * H f y * H x₂ c * star (H f c)) * (H x₁ k * star (H x₂ k)) := by
    intro k
    rw [crossingEntry_fin, crossingEntry_fin]
    linear_combination ((n : ℂ)⁻¹ * (n : ℂ)⁻¹ * star (H x₁ y) * H f y * H x₂ c * star (H f c) *
      (H x₁ k * star (H x₂ k))) * had_unit hH f k
  rw [Finset.sum_congr rfl fun k _ => term k, ← Finset.mul_sum, had_row hH]
  by_cases h : x₁ = x₂
  · simp only [h, ↓reduceIte]
    rw [crossingEntry_fin]
    field_simp
  · simp only [h, ↓reduceIte, mul_zero]

include hH in
/-- The counit flip of the crossing on the strand `A_L`. -/
theorem crossing_counitL (f c y : Fin n) :
    ∑ x : Fin n, crossingEntry H f.val c.val y.val x.val = if c = y then 1 else 0 := by
  have hn := natCast_ne_zero_of_fin f
  have term : ∀ x : Fin n, crossingEntry H f.val c.val y.val x.val =
      ((n : ℂ)⁻¹ * star (H f c) * H f y) * (star (H x y) * H x c) := by
    intro x
    rw [crossingEntry_fin]
    ring
  rw [Finset.sum_congr rfl fun x _ => term x, ← Finset.mul_sum, had_col hH]
  by_cases h : c = y
  · simp only [h, ↓reduceIte]
    field_simp
    linear_combination had_unit hH f y
  · have h' : ¬ y = c := fun e => h e.symm
    simp only [h, h', ↓reduceIte, mul_zero]

variable (dim : ℕ → ℕ)

include hH in
/-- The empty COPY product has the opposite square of a decoder of `A_R` (the counit flip). -/
theorem oppSquareR_nil (hL : Blocks ℂ) : OppSquareR n H dim hL [] (fun _ _ => 1) := by
  intro x f c hx hf hc y hy
  cases hy
  have e := crossing_counitR hH ⟨x, hx⟩ ⟨c, hc⟩ ⟨f, hf⟩
  simp only [mul_one, sumOver, wordBlock, one_mul]
  rw [e]
  by_cases h : f = x
  · simp [h]
  · have : ¬ (⟨f, hf⟩ : Fin n) = ⟨x, hx⟩ := fun e => h (congrArg Fin.val e)
    simp [this, h]

include hH in
/-- The empty COPY product has the opposite square of a decoder of `A_L`. -/
theorem oppSquareL_nil (hR : Blocks ℂ) : OppSquareL n H dim hR [] (fun _ _ => 1) := by
  intro y f c hy hf hc z hz
  cases hz
  have e := crossing_counitL hH ⟨f, hf⟩ ⟨c, hc⟩ ⟨y, hy⟩
  simp only [mul_one, sumOver, wordBlock, one_mul]
  rw [e]
  by_cases h : c = y
  · simp [h]
  · have : ¬ (⟨c, hc⟩ : Fin n) = ⟨y, hy⟩ := fun e => h (congrArg Fin.val e)
    simp [this, h]

include hH in
/-- **Opposite squares of decoders of `A_R` are closed under COPY product** (Lemma 14.7: the
opposite physical wire passes the two inputs in sequence and their outputs are multiplied, by the COPY
square of the crossing). -/
theorem oppSquareR_append {hL : Blocks ℂ} {u v : Word} {T U : ℕ → List ℕ → ℂ}
    (hT : OppSquareR n H dim hL u T) (hU : OppSquareR n H dim hL v U) :
    OppSquareR n H dim hL (u ++ v) (fun p y => T p (y.take u.length) * U p (y.drop u.length)) := by
  intro x f c hx hf hc y hy
  obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := valid_append_iff.mp hy
  have l₁ : y₁.length = u.length := h₁.length
  have e₁ : (y₁ ++ y₂).take u.length = y₁ := by rw [← l₁]; exact List.take_left' rfl
  have e₂ : (y₁ ++ y₂).drop u.length = y₂ := by rw [← l₁]; exact List.drop_left' rfl
  simp only [e₁, e₂]
  rw [sumOver_append_words]
  -- the right side: the passage of `A_L` crosses the two inputs in sequence
  have step : ∀ y'₁, Valid dim u y'₁ → sumOver dim v (fun y'₂ =>
      T c ((y'₁ ++ y'₂).take u.length) * U c ((y'₁ ++ y'₂).drop u.length) *
        wordBlock n hL (u ++ v) f x (y'₁ ++ y'₂) (y₁ ++ y₂)) =
      ∑ k : Fin n, (T c y'₁ * wordBlock n hL u k.val x y'₁ y₁) *
        sumOver dim v (fun y'₂ => U c y'₂ * wordBlock n hL v f k.val y'₂ y₂) := by
    intro y'₁ v'₁
    have l'₁ : y'₁.length = u.length := v'₁.length
    rw [Finset.sum_congr rfl fun (k : Fin n) _ => (sumOver_mul_left dim v
      (T c y'₁ * wordBlock n hL u k.val x y'₁ y₁) (fun y'₂ => U c y'₂ * wordBlock n hL v f k.val y'₂ y₂)).symm,
      ← sumOver_fin_sum]
    refine sumOver_congr dim v fun y'₂ _ => ?_
    rw [← l'₁, List.take_left' rfl, List.drop_left' rfl,
      wordBlock_append n hL v f y'₂ y₂ u x y'₁ y₁ hx l'₁ l₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [sumOver_congr dim u step, sumOver_fin_sum]
  have each : ∀ k : Fin n, sumOver dim u (fun y'₁ => (T c y'₁ * wordBlock n hL u k.val x y'₁ y₁) *
      sumOver dim v (fun y'₂ => U c y'₂ * wordBlock n hL v f k.val y'₂ y₂)) =
      (∑ z : Fin n, star (crossingEntry H x z.val c k.val) * T z.val y₁) *
        (∑ z' : Fin n, star (crossingEntry H k.val z'.val c f) * U z'.val y₂) := by
    intro k
    rw [sumOver_mul_right', hT x k.val c hx k.isLt hc y₁ h₁, hU k.val f c k.isLt hf hc y₂ h₂]
  simp only [each]
  -- the chain identity of the crossing
  have expand : (∑ k : Fin n, (∑ z : Fin n, star (crossingEntry H x z.val c k.val) * T z.val y₁) *
      (∑ z' : Fin n, star (crossingEntry H k.val z'.val c f) * U z'.val y₂)) =
      ∑ z : Fin n, ∑ z' : Fin n, T z.val y₁ * U z'.val y₂ *
        ∑ k : Fin n, star (crossingEntry H x z.val c k.val) * star (crossingEntry H k.val z'.val c f) := by
    calc (∑ k : Fin n, (∑ z : Fin n, star (crossingEntry H x z.val c k.val) * T z.val y₁) *
          (∑ z' : Fin n, star (crossingEntry H k.val z'.val c f) * U z'.val y₂))
        = ∑ k : Fin n, ∑ z : Fin n, ∑ z' : Fin n, (star (crossingEntry H x z.val c k.val) * T z.val y₁) *
            (star (crossingEntry H k.val z'.val c f) * U z'.val y₂) := by
          simp only [Finset.sum_mul_sum]
      _ = ∑ z : Fin n, ∑ k : Fin n, ∑ z' : Fin n, (star (crossingEntry H x z.val c k.val) * T z.val y₁) *
            (star (crossingEntry H k.val z'.val c f) * U z'.val y₂) := Finset.sum_comm
      _ = ∑ z : Fin n, ∑ z' : Fin n, ∑ k : Fin n, (star (crossingEntry H x z.val c k.val) * T z.val y₁) *
            (star (crossingEntry H k.val z'.val c f) * U z'.val y₂) :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  rw [expand]
  have cx := fun (z z' : Fin n) => crossing_chainR hH ⟨x, hx⟩ z z' ⟨c, hc⟩ ⟨f, hf⟩
  simp only at cx
  simp only [cx, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z (fun z' _ hz' => by simp [Ne.symm hz']) (by simp)]
  simp only [ite_true]
  ring

include hH in
/-- **Opposite squares of decoders of `A_L` are closed under COPY product.** -/
theorem oppSquareL_append {hR : Blocks ℂ} {u v : Word} {T U : ℕ → List ℕ → ℂ}
    (hT : OppSquareL n H dim hR u T) (hU : OppSquareL n H dim hR v U) :
    OppSquareL n H dim hR (u ++ v) (fun p y => T p (y.take u.length) * U p (y.drop u.length)) := by
  intro y f c hy hf hc z hz
  obtain ⟨z₁, z₂, rfl, h₁, h₂⟩ := valid_append_iff.mp hz
  have l₁ : z₁.length = u.length := h₁.length
  have e₁ : (z₁ ++ z₂).take u.length = z₁ := by rw [← l₁]; exact List.take_left' rfl
  have e₂ : (z₁ ++ z₂).drop u.length = z₂ := by rw [← l₁]; exact List.drop_left' rfl
  simp only [e₁, e₂]
  rw [sumOver_append_words]
  have step : ∀ z'₁, Valid dim u z'₁ → sumOver dim v (fun z'₂ =>
      T f ((z'₁ ++ z'₂).take u.length) * U f ((z'₁ ++ z'₂).drop u.length) *
        wordBlock n hR (u ++ v) c y (z'₁ ++ z'₂) (z₁ ++ z₂)) =
      ∑ k : Fin n, (T f z'₁ * wordBlock n hR u k.val y z'₁ z₁) *
        sumOver dim v (fun z'₂ => U f z'₂ * wordBlock n hR v c k.val z'₂ z₂) := by
    intro z'₁ v'₁
    have l'₁ : z'₁.length = u.length := v'₁.length
    rw [Finset.sum_congr rfl fun (k : Fin n) _ => (sumOver_mul_left dim v
      (T f z'₁ * wordBlock n hR u k.val y z'₁ z₁) (fun z'₂ => U f z'₂ * wordBlock n hR v c k.val z'₂ z₂)).symm,
      ← sumOver_fin_sum]
    refine sumOver_congr dim v fun z'₂ _ => ?_
    rw [← l'₁, List.take_left' rfl, List.drop_left' rfl,
      wordBlock_append n hR v c z'₂ z₂ u y z'₁ z₁ hy l'₁ l₁, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [sumOver_congr dim u step, sumOver_fin_sum]
  have each : ∀ k : Fin n, sumOver dim u (fun z'₁ => (T f z'₁ * wordBlock n hR u k.val y z'₁ z₁) *
      sumOver dim v (fun z'₂ => U f z'₂ * wordBlock n hR v c k.val z'₂ z₂)) =
      (∑ x₁ : Fin n, crossingEntry H f k.val y x₁.val * T x₁.val z₁) *
        (∑ x₂ : Fin n, crossingEntry H f c k.val x₂.val * U x₂.val z₂) := by
    intro k
    rw [sumOver_mul_right', hT y f k.val hy hf k.isLt z₁ h₁, hU k.val f c k.isLt hf hc z₂ h₂]
  simp only [each]
  have expand : (∑ k : Fin n, (∑ x₁ : Fin n, crossingEntry H f k.val y x₁.val * T x₁.val z₁) *
      (∑ x₂ : Fin n, crossingEntry H f c k.val x₂.val * U x₂.val z₂)) =
      ∑ x₁ : Fin n, ∑ x₂ : Fin n, T x₁.val z₁ * U x₂.val z₂ *
        ∑ k : Fin n, crossingEntry H f k.val y x₁.val * crossingEntry H f c k.val x₂.val := by
    calc (∑ k : Fin n, (∑ x₁ : Fin n, crossingEntry H f k.val y x₁.val * T x₁.val z₁) *
          (∑ x₂ : Fin n, crossingEntry H f c k.val x₂.val * U x₂.val z₂))
        = ∑ k : Fin n, ∑ x₁ : Fin n, ∑ x₂ : Fin n, (crossingEntry H f k.val y x₁.val * T x₁.val z₁) *
            (crossingEntry H f c k.val x₂.val * U x₂.val z₂) := by
          simp only [Finset.sum_mul_sum]
      _ = ∑ x₁ : Fin n, ∑ k : Fin n, ∑ x₂ : Fin n, (crossingEntry H f k.val y x₁.val * T x₁.val z₁) *
            (crossingEntry H f c k.val x₂.val * U x₂.val z₂) := Finset.sum_comm
      _ = ∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ k : Fin n, (crossingEntry H f k.val y x₁.val * T x₁.val z₁) *
            (crossingEntry H f c k.val x₂.val * U x₂.val z₂) :=
          Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  rw [expand]
  have cx := fun (x₁ x₂ : Fin n) => crossing_chainL hH ⟨f, hf⟩ ⟨y, hy⟩ ⟨c, hc⟩ x₁ x₂
  simp only at cx
  simp only [cx, mul_ite, mul_zero]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_eq_single x₁ (fun x₂ _ hx₂ => by simp [Ne.symm hx₂]) (by simp)]
  simp only [ite_true]
  ring

end SymPlGH.Decision.Even.Open
