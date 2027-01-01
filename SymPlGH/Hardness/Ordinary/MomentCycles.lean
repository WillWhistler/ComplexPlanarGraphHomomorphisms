module

public import SymPlGH.Hardness.Sorted.CyclesParity

/-!
# Translation signs from the matchgate product form

Lemma 37.2 (the nonnegative unary is
constant, Lemma 31.7) and the translation sign (simultaneous translation acts by a
sign, Lemma 31.7), both from the matchgate product form of Section 27, in the form
`PlaneClass.prodMG_of_normalized`: the Walsh transform of a nonzero member
is supported on label tuples of one sum `ε`.

* `Moments.const_of_unary_mem`: a nonnegative unary of a plane class is
  constant. At arity one the matchgate product form holds in every class
  (`normalizedProductForm_one`), so no further input is used: the Walsh
  transform of the unary is supported at the single label `ε`, so the unary
  is a multiple of the character `χ_ε`, and a nonnegative function with
  constant square is constant.
* `Moments.translate_eq_of_mem`: a member of arity `n + 1` with the
  normalized product form at that arity is multiplied by `χ_ε(t)` under the
  translation of every leg by `t` (Walsh inversion); if its values on the
  diagonal are one nonzero constant, then `χ_ε = 1` and it is invariant.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Moments

open SymPlGH.Hardness.Sorted.Cycles
open PlanarHom.Boolean (Cube)

variable {e : ℕ} {G : Type} {group : Fin e → G}

/-- Boolean characters are symmetric in the character and the point. -/
theorem chr_symm (a x : Cube e) : chr a x = chr x a :=
  SymPlGH.IsingProbes.booleanCharacter_symm a x

/-- Boolean characters are multiplicative in the point. -/
theorem chr_cadd_right (a x t : Cube e) : chr a (cadd x t) = chr a x * chr a t := by
  rw [chr_symm a (cadd x t), chr_symm a x, chr_symm a t, chr_mul_chr]

/-- A Boolean character value squares to one. -/
theorem chr_mul_self (a x : Cube e) : chr a x * chr a x = 1 := by
  rw [chr_mul_chr, cadd_self, chr_cube0]

/-- The product of the characters of several labels at `t` is the character of their sum. -/
theorem prod_chr_eq_listSum : ∀ (n : ℕ) (a : Fin n → Cube e) (t : Cube e),
    ∏ k, chr (a k) t = chr (listSum (List.ofFn a)) t
  | 0, a, t => by simp [chr_cube0]
  | n + 1, a, t => by
    rw [Fin.prod_univ_succ, prod_chr_eq_listSum n, List.ofFn_succ, listSum_cons, chr_mul_chr]

/-- **The constant unary** from the matchgate product form at arity one: a nonnegative unary of a plane
class is constant. -/
theorem const_of_unary_mem (C' : PlaneClass group) {w : Cube e → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hmem : (fun l : List (Cube e) => (w (l.getD 0 cube0) : ℂ)) ∈ C'.mem 1) :
    ∀ y y', w y = w y' := by
  by_cases hz : ∃ y0, w y0 ≠ 0
  swap
  · push Not at hz
    intro y y'; rw [hz y, hz y']
  obtain ⟨y0, hy0⟩ := hz
  set f : SymPlGH.Hardness.Sorted.Cycles.Tensor e := fun l => (w (l.getD 0 cube0) : ℂ)
  obtain ⟨-, ε, -, hε⟩ := C'.prodMG_of_normalized (n := 0) (fun h => absurd h (by omega)) hmem
    ⟨fun _ => y0, by simpa [f] using hy0⟩
  have hsupp : ∀ b, b ≠ ε → walshL [b] f = 0 := by
    intro b hb
    by_contra hne
    exact hb (by simpa using hε [b] rfl hne)
  have hinv : ∀ y, (2 : ℂ) ^ e * (w y : ℂ) = walshL [ε] f * chr ε y := by
    intro y
    have h := unary_inversion f y
    rw [Finset.sum_eq_single ε (fun b _ hb => by rw [hsupp b hb, zero_mul]) (by simp)] at h
    simpa [f] using h.symm
  have hsq : ∀ y y', (w y) ^ 2 = (w y') ^ 2 := by
    intro y y'
    have h2 : ((2 : ℂ) ^ e) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ two_ne_zero)
    have e1 : ((2 : ℂ) ^ e) ^ 2 * ((w y : ℂ)) ^ 2 = (walshL [ε] f) ^ 2 := by
      rw [← mul_pow, hinv y, mul_pow, sq (chr ε y), chr_mul_self, mul_one]
    have e2 : ((2 : ℂ) ^ e) ^ 2 * ((w y' : ℂ)) ^ 2 = (walshL [ε] f) ^ 2 := by
      rw [← mul_pow, hinv y', mul_pow, sq (chr ε y'), chr_mul_self, mul_one]
    have := mul_left_cancel₀ h2 (e1.trans e2.symm)
    exact_mod_cast this
  intro y y'
  exact (pow_left_inj₀ (hw y) (hw y') two_ne_zero).mp (hsq y y')

/-- Simultaneous translation of every leg multiplies a member by the
character of its Walsh parity. -/
theorem translate_eq_chr_of_mem (C' : PlaneClass group) {n : ℕ}
    (hC : 2 ≤ n + 1 → NormalizedProductForm C' (n + 1)) {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (hf : f ∈ C'.mem (n + 1))
    (hnz : ∃ x : Fin (n + 1) → Cube e, f (List.ofFn x) ≠ 0) :
    ∃ ε : Cube e, ∀ (y : Fin (n + 1) → Cube e) (t : Cube e),
      f (List.ofFn fun k => cadd (y k) t) = chr ε t * f (List.ofFn y) := by
  obtain ⟨-, ε, -, hε⟩ := C'.prodMG_of_normalized hC hf hnz
  refine ⟨ε, fun y t => ?_⟩
  have h2 : (2 : ℂ) ^ (e * (n + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
  apply mul_left_cancel₀ h2
  rw [← walsh_inversion, mul_left_comm, ← walsh_inversion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : walsh (n + 1) f a = 0
  · simp [ha]
  · have hs : listSum (List.ofFn a) = ε := by
      refine hε _ (by simp) ?_
      rwa [walshL_ofFn]
    have hp : ∏ k, chr (a k) (cadd (y k) t) = (∏ k, chr (a k) (y k)) * chr ε t := by
      simp only [chr_cadd_right, Finset.prod_mul_distrib, prod_chr_eq_listSum, hs]
    rw [hp]; ring

/-- **Lemma 37.5**: a member of arity `n + 1` (with the normalized product form
at that arity) that is one nonzero constant on the diagonal is invariant
under the simultaneous translation of its legs. -/
theorem translate_eq_of_mem (C' : PlaneClass group) {n : ℕ}
    (hC : 2 ≤ n + 1 → NormalizedProductForm C' (n + 1)) {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} (hf : f ∈ C'.mem (n + 1))
    {κ : ℂ} (hκ : κ ≠ 0) (hdiag : ∀ x : Cube e, f (List.ofFn fun _ : Fin (n + 1) => x) = κ)
    (y : Fin (n + 1) → Cube e) (t : Cube e) :
    f (List.ofFn fun k => cadd (y k) t) = f (List.ofFn y) := by
  obtain ⟨ε, hε⟩ := translate_eq_chr_of_mem C' hC hf ⟨fun _ => cube0, by rw [hdiag]; exact hκ⟩
  have h1 : chr ε t = 1 := by
    have := hε (fun _ => cube0) t
    simp only [cube0_cadd, hdiag] at this
    exact (mul_eq_right₀ hκ).mp this.symm
  rw [hε, h1, one_mul]

end SymPlGH.Hardness.Ordinary.Moments
