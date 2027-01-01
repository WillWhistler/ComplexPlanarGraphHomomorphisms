module

public import Mathlib

/-!
# The image parts of a weight (Section 14.6, Lemma 14.18, the part `The parts of the weight')

Let `E'_0` be the sum of the averaging projections of sets of `s` colours (the parts of the weight), and let
`W` be a unitary with `W 𝟙 = 𝟙` such that `A = W E'_0` has nonnegative entries. Then `A` has, in each column,
exactly `s` nonzero entries, all equal to `1/s`: the column of `z` is the averaging vector of the image of the
part of `z` (`imageParts`).

The proof: the column of `z` is `s⁻¹ w(·, q)` with `w(x, q) = ∑_{z' ∈ q} W(x, z')`, `q` the part of `z`;
`A^*A = E'_0` gives `∑_x w(x, q) w(x, q') = s [q = q']`, and `∑_q w(x, q) = 1`; nonnegative functions with
these properties are indicators of sets of `s` colours.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsImageParts

open Matrix
open scoped ComplexOrder ComplexConjugate

variable {ι Q : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]

/-- **The image parts**: each column of `A = W E'_0` has exactly `s` nonzero entries, all `1/s`. -/
theorem imageParts (s : ℕ) (hs : 0 < s) (part : ι → Q)
    (card : ∀ q, (Finset.univ.filter fun x => part x = q).card = s)
    (E0 W : Matrix ι ι ℂ) (hE : ∀ x z, E0 x z = if part x = part z then (s : ℂ)⁻¹ else 0)
    (hU : Wᴴ * W = 1) (h1 : W *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) (hnn : ∀ x z, 0 ≤ (W * E0) x z) (z : ι) :
    (Finset.univ.filter fun x => (W * E0) x z ≠ 0).card = s ∧
      ∀ x, (W * E0) x z ≠ 0 → (W * E0) x z = (s : ℂ)⁻¹ := by
  classical
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set w : ι → Q → ℂ := fun x q => ∑ z' ∈ Finset.univ.filter (fun z' => part z' = q), W x z' with hw
  have rep : ∀ q, ∃ z, part z = q := fun q => by
    have : 0 < (Finset.univ.filter fun x => part x = q).card := by rw [card]; exact hs
    obtain ⟨a, ha⟩ := Finset.card_pos.mp this
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  have Acol : ∀ x z, (W * E0) x z = (s : ℂ)⁻¹ * w x (part z) := fun x z => by
    rw [Matrix.mul_apply, hw, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [hE]
    split_ifs <;> ring
  have wnn : ∀ x q, 0 ≤ w x q := fun x q => by
    obtain ⟨z, rfl⟩ := rep q
    have := hnn x z
    rw [Acol] at this
    have e : w x (part z) = (s : ℂ) * ((s : ℂ)⁻¹ * w x (part z)) := by field_simp
    rw [e]
    exact mul_nonneg (by exact_mod_cast hs.le) this
  set u : ι → Q → ℝ := fun x q => (w x q).re with hu
  have wu : ∀ x q, w x q = (u x q : ℂ) := fun x q => by
    have := Complex.nonneg_iff.mp (wnn x q)
    apply Complex.ext <;> simp [hu, this.2.symm]
  have unn : ∀ x q, 0 ≤ u x q := fun x q => (Complex.nonneg_iff.mp (wnn x q)).1
  -- orthogonality of the columns of `w`
  have orth : ∀ q q', ∑ x, u x q * u x q' = if q = q' then (s : ℝ) else 0 := fun q q' => by
    have hc : ∑ x, conj (w x q) * w x q' = if q = q' then (s : ℂ) else 0 := by
      have u1 : ∀ a b, ∑ x, conj (W x a) * W x b = if a = b then 1 else 0 := fun a b => by
        have := congrFun (congrFun hU a) b
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      have ex : ∀ x, conj (w x q) * w x q' = ∑ a ∈ Finset.univ.filter (fun b => part b = q),
          ∑ b ∈ Finset.univ.filter (fun b => part b = q'), conj (W x a) * W x b := fun x => by
        simp only [hw, map_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Finset.sum_congr rfl fun x _ => ex x, Finset.sum_comm]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
      simp only [u1]
      by_cases hq : q = q'
      · subst hq
        rw [if_pos rfl]
        rw [Finset.sum_congr rfl fun a (ha : a ∈ Finset.univ.filter fun b => part b = q) => by
          rw [Finset.sum_ite_eq, if_pos ha]]
        rw [Finset.sum_const, card, nsmul_eq_mul, mul_one]
      · rw [if_neg hq]
        refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
        rw [if_neg]
        rintro rfl
        exact hq ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
    simp only [wu, Complex.conj_ofReal] at hc
    have : ((∑ x, u x q * u x q' : ℝ) : ℂ) = ((if q = q' then (s : ℝ) else 0 : ℝ) : ℂ) := by
      push_cast; rw [hc]; split_ifs <;> simp
    exact_mod_cast this
  have rowsum : ∀ x, ∑ q, u x q = 1 := fun x => by
    have h := congrFun h1 x
    simp only [mulVec, dotProduct, mul_one] at h
    rw [← Finset.sum_fiberwise_of_maps_to (g := part) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)] at h
    have : ((∑ q, u x q : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← h]
      exact Finset.sum_congr rfl fun q _ => (wu x q).symm
    exact_mod_cast this
  have disj : ∀ x q q', q ≠ q' → u x q * u x q' = 0 := fun x q q' hne => by
    have := orth q q'
    rw [if_neg hne] at this
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (unn x q) (unn x q')).mp this x
      (Finset.mem_univ _)
  have idem : ∀ x q, u x q * u x q = u x q := fun x q => by
    have : u x q * ∑ q', u x q' = u x q * u x q := by
      rw [Finset.mul_sum, Finset.sum_eq_single q (fun q' _ hq' => disj x q q' (Ne.symm hq')) (by simp)]
    rw [rowsum, mul_one] at this
    exact this.symm
  have zo : ∀ x q, u x q = 0 ∨ u x q = 1 := fun x q => by
    have h := idem x q
    rcases mul_eq_zero.mp (show u x q * (u x q - 1) = 0 by rw [mul_sub, h, mul_one, sub_self]) with h' | h'
    · exact Or.inl h'
    · exact Or.inr (sub_eq_zero.mp h')
  -- the column of `z`
  set q := part z
  have ne_iff : ∀ x, (W * E0) x z ≠ 0 ↔ u x q = 1 := fun x => by
    rw [Acol, wu]
    constructor
    · intro h
      rcases zo x q with h0 | h0
      · exact absurd (by rw [h0]; simp) h
      · exact h0
    · intro h; rw [h]; simp [hs']
  refine ⟨?_, fun x hx => ?_⟩
  · have count : ∑ x, u x q * u x q = s := by rw [orth, if_pos rfl]
    simp only [idem] at count
    have : (Finset.univ.filter fun x => (W * E0) x z ≠ 0) = Finset.univ.filter fun x => u x q = 1 := by
      ext x; simp [ne_iff]
    rw [this]
    have e : ∑ x, u x q = ∑ x ∈ Finset.univ.filter (fun x => u x q = 1), (1 : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by rcases zo x q with h | h <;> simp [h]
    rw [e, Finset.sum_const, nsmul_eq_mul, mul_one] at count
    exact_mod_cast count
  · rw [Acol, wu, (ne_iff x).mp hx]; simp

end SymPlGH.Paper.StepsImageParts
