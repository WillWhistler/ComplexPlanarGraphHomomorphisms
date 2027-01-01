module

public import SymPlGH.Even.Direct.IslandOppositeCube

/-!
# The crossing at the leg of a decoder

Section 14 (the crossing `s_1 = q⁻¹ H_(x c) conj H_(f c) conj H_(x y) H_(f y)` of
the two shores over a Hadamard matrix), Lemma 14.20 (the opposite square of a decoder), Lemma 14.22
(proof of (c): the contractions `Σ_k κ_s(f,c;k,x_1) κ_s(f,k;y,x_2) = [x_1 = x_2] κ_s(f,c;y,x_1)`
and `Σ_f κ_s(f,c;y,x) = [c = y]`). The opposite strand passes
the leg of a decoder of the shore `s` with the coefficients `legKappa` (the crossing for the shore L, its inverse for
the shore R, in the forms of the opposite squares of the table). These coefficients compose at a COPY node of the leg
(`legKappa_merge`: two legs of one colour pass as one), close at its counit (`legKappa_counit`), sum to the identity
over the colour of the leg (`legKappa_xsum`), and are inverted by the crossing at the other end of a strip
(`legKappa_strip_false`, `legKappa_strip_true`); the crossing is symmetric under the exchange of its inputs and outputs
with the shores swapped (`crossingEntry_swap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH
open scoped BigOperators

variable {K : Type} [Field K] [StarRing K] {q : ℕ} {H : Matrix (Fin q) (Fin q) K}

/-- The coefficient with which the opposite strand passes the leg of a decoder of the shore `s`
(Lemmas 14.20 and 14.22): `s_1(f, c; y, x)` for the shore L, `conj s_1(y, x; f, c)` for the shore R. -/
def legKappa (H : Matrix (Fin q) (Fin q) K) (s : Bool) (f c y x : ℕ) : K :=
  if s then star (crossingEntry H y x f c) else crossingEntry H f c y x

/-- **The crossing with its shores swapped** (Theorem 14.1): `s_1(f, c; y, x) = s_1(x, y; c, f)`. -/
theorem crossingEntry_swap (f c y x : ℕ) : crossingEntry H f c y x = crossingEntry H x y c f := by
  unfold crossingEntry
  ring

/-- The leg crossing coefficient at values, in closed form. -/
theorem legKappa_fin (s : Bool) (f c y x : Fin q) :
    legKappa H s f.val c.val y.val x.val =
      if s then (q : K)⁻¹ * star (H c x) * H y x * H c f * star (H y f)
      else (q : K)⁻¹ * H x c * star (H f c) * star (H x y) * H f y := by
  cases s
  · simp [legKappa,crossingEntry,natEntry_fin_fin]
  · simp only [legKappa,crossingEntry,natEntry_fin_fin,↓reduceIte,star_mul',star_star,star_inv₀,star_natCast]

/-- **Two legs of one colour pass as one** (Lemma 14.22, the COPY node of the strand): the opposite strand passing two
legs in turn gives the coefficient of one leg when the legs agree, zero otherwise. -/
theorem legKappa_merge (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (s : Bool) (f c y x₁ x₂ : Fin q) :
    ∑ k : Fin q, legKappa H s f.val c.val k.val x₁.val * legKappa H s f.val k.val y.val x₂.val =
      if x₁ = x₂ then legKappa H s f.val c.val y.val x₁.val else 0 := by
  simp only [legKappa_fin]
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte]
    have pt : ∀ k : Fin q, (q : K)⁻¹ * H x₁ c * star (H f c) * star (H x₁ k) * H f k *
        ((q : K)⁻¹ * H x₂ k * star (H f k) * star (H x₂ y) * H f y) =
        (q : K)⁻¹ * (q : K)⁻¹ * (H x₁ c * star (H f c) * star (H x₂ y) * H f y) * (star (H x₁ k) * H x₂ k) *
          (H f k * star (H f k)) := fun k => by ring
    simp only [pt,hadamard_entry_norm' hH,mul_one]
    rw [← Finset.mul_sum,hadamard_rows hH]
    by_cases e : x₁ = x₂
    · subst e
      simp only [↓reduceIte]
      field_simp
    · simp [e]
  · simp only [↓reduceIte]
    have pt : ∀ k : Fin q, (q : K)⁻¹ * star (H c x₁) * H k x₁ * H c f * star (H k f) *
        ((q : K)⁻¹ * star (H k x₂) * H y x₂ * H k f * star (H y f)) =
        (q : K)⁻¹ * (q : K)⁻¹ * (star (H c x₁) * H c f * H y x₂ * star (H y f)) * (star (H k x₂) * H k x₁) *
          (H k f * star (H k f)) := fun k => by ring
    simp only [pt,hadamard_entry_norm' hH,mul_one]
    rw [← Finset.mul_sum,hadamard_cols hH]
    by_cases e : x₁ = x₂
    · subst e
      simp only [↓reduceIte]
      field_simp
    · simp [Ne.symm e,e]

/-- **The counit flip** (Lemma 14.22): the leg closed by the counit passes the opposite strand unchanged. -/
theorem legKappa_counit (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (s : Bool) (c y x : Fin q) :
    ∑ f : Fin q, legKappa H s f.val c.val y.val x.val = if c = y then 1 else 0 := by
  simp only [legKappa_fin]
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte]
    have pt : ∀ f : Fin q, (q : K)⁻¹ * H x c * star (H f c) * star (H x y) * H f y =
        (q : K)⁻¹ * (H x c * star (H x y)) * (star (H f c) * H f y) := fun f => by ring
    simp only [pt]
    rw [← Finset.mul_sum,hadamard_cols hH]
    by_cases e : c = y
    · subst e
      simp only [↓reduceIte]
      rw [hadamard_entry_norm' hH]
      field_simp
    · simp [e]
  · simp only [↓reduceIte]
    have pt : ∀ f : Fin q, (q : K)⁻¹ * star (H c x) * H y x * H c f * star (H y f) =
        (q : K)⁻¹ * (star (H c x) * H y x) * (star (H y f) * H c f) := fun f => by ring
    simp only [pt]
    rw [← Finset.mul_sum,hadamard_rows hH]
    by_cases e : c = y
    · subst e
      simp only [↓reduceIte]
      rw [hadamard_entry_norm hH]
      field_simp
    · simp [Ne.symm e,e]

/-- **The leg summed over its colour** (Theorem 14.1): the opposite strand passing a leg of every
colour, the colours summed,
passes unchanged. -/
theorem legKappa_xsum (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (s : Bool) (f c y : Fin q) :
    ∑ x : Fin q, legKappa H s f.val c.val y.val x.val = if c = y then 1 else 0 := by
  simp only [legKappa_fin]
  cases s
  · simp only [Bool.false_eq_true,↓reduceIte]
    have pt : ∀ x : Fin q, (q : K)⁻¹ * H x c * star (H f c) * star (H x y) * H f y =
        (q : K)⁻¹ * (star (H f c) * H f y) * (star (H x y) * H x c) := fun x => by ring
    simp only [pt]
    rw [← Finset.mul_sum,hadamard_cols hH]
    by_cases e : c = y
    · subst e
      simp only [↓reduceIte]
      rw [hadamard_entry_norm hH]
      field_simp
    · simp [Ne.symm e,e]
  · simp only [↓reduceIte]
    have pt : ∀ x : Fin q, (q : K)⁻¹ * star (H c x) * H y x * H c f * star (H y f) =
        (q : K)⁻¹ * (H c f * star (H y f)) * (star (H c x) * H y x) := fun x => by ring
    simp only [pt]
    rw [← Finset.mul_sum,hadamard_rows hH]
    by_cases e : c = y
    · subst e
      simp only [↓reduceIte]
      rw [hadamard_entry_norm' hH]
      field_simp
    · simp [e]

/-- **The crossings at the two ends of a strip of the shore L cancel** (Lemma 14.22):
`Σ_(k₁, v) s_1(v, k₁; k₂, x') conj s_1(z₀, w₀; k₁, v) = [z₀ = x'][w₀ = k₂]`. -/
theorem legKappa_strip_false (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (k₂ x' z₀ w₀ : Fin q) :
    ∑ k₁ : Fin q, ∑ v : Fin q, crossingEntry H v.val k₁.val k₂.val x'.val *
        star (crossingEntry H z₀.val w₀.val k₁.val v.val) =
      if z₀ = x' ∧ w₀ = k₂ then 1 else 0 := by
  simp only [crossingEntry,natEntry_fin_fin,star_mul',star_star,star_inv₀,star_natCast]
  have pt : ∀ k₁ v : Fin q, (q : K)⁻¹ * H x' k₁ * star (H v k₁) * star (H x' k₂) * H v k₂ *
      ((q : K)⁻¹ * star (H v w₀) * H z₀ w₀ * H v k₁ * star (H z₀ k₁)) =
      (q : K)⁻¹ * (q : K)⁻¹ * (star (H x' k₂) * H z₀ w₀) * (star (H z₀ k₁) * H x' k₁) * (star (H v w₀) * H v k₂) *
        (star (H v k₁) * H v k₁) := fun k₁ v => by ring
  simp only [pt,hadamard_entry_norm hH,mul_one]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [hadamard_rows hH,hadamard_cols hH]
  by_cases e₁ : z₀ = x' <;> by_cases e₂ : w₀ = k₂
  · subst e₁; subst e₂
    simp only [and_self,↓reduceIte]
    rw [hadamard_entry_norm hH]
    field_simp
  all_goals simp [e₁,e₂]

/-- **The crossings at the two ends of a strip of the shore R cancel** (Lemma 14.22):
`Σ_(k₁, v) conj s_1(k₂, x'; v, k₁) s_1(k₁, v; v₀, k₀) = [v₀ = x'][k₀ = k₂]`. -/
theorem legKappa_strip_true (hH : H.IsHadamard) (hq : (q : K) ≠ 0) (k₂ x' v₀ k₀ : Fin q) :
    ∑ k₁ : Fin q, ∑ v : Fin q, star (crossingEntry H k₂.val x'.val v.val k₁.val) *
        crossingEntry H k₁.val v.val v₀.val k₀.val =
      if v₀ = x' ∧ k₀ = k₂ then 1 else 0 := by
  simp only [crossingEntry,natEntry_fin_fin,star_mul',star_star,star_inv₀,star_natCast]
  have pt : ∀ k₁ v : Fin q, (q : K)⁻¹ * star (H k₁ x') * H k₂ x' * H k₁ v * star (H k₂ v) *
      ((q : K)⁻¹ * H k₀ v * star (H k₁ v) * star (H k₀ v₀) * H k₁ v₀) =
      (q : K)⁻¹ * (q : K)⁻¹ * (H k₂ x' * star (H k₀ v₀)) * (star (H k₁ x') * H k₁ v₀) * (star (H k₂ v) * H k₀ v) *
        (H k₁ v * star (H k₁ v)) := fun k₁ v => by ring
  simp only [pt,hadamard_entry_norm' hH,mul_one]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [hadamard_cols hH,hadamard_rows hH]
  by_cases e₁ : v₀ = x' <;> by_cases e₂ : k₀ = k₂
  · subst e₁; subst e₂
    simp only [and_self,↓reduceIte]
    rw [hadamard_entry_norm' hH]
    field_simp
  · have e₂' : ¬ k₂ = k₀ := fun h => e₂ h.symm
    simp [e₁,e₂,e₂']
  · have e₁' : ¬ x' = v₀ := fun h => e₁ h.symm
    simp [e₁,e₂,e₁']
  · have e₁' : ¬ x' = v₀ := fun h => e₁ h.symm
    have e₂' : ¬ k₂ = k₀ := fun h => e₂ h.symm
    simp [e₁,e₂,e₁',e₂']

end SymPlGH.Record.Direct
