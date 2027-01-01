module

public import Mathlib

/-!
# Twins of a core (Lemma 50.24)

Let `A` be a symmetric matrix of order `n` whose entries have absolute value one, whose first row
consists of ones and whose rows are pairwise orthogonal or equal, and let `m` be the number of its
distinct rows. Then every row occurs `n / m` times, and the matrix of order `m` obtained by keeping
one colour of each class of equal rows is symmetric with pairwise orthogonal rows.

The proof is that of the paper: with `w` the sizes of the classes and `Â` the matrix on a choice
of one colour per class, the orthogonality of the rows of `A` says `Â diag(w) Âᴴ = n I`; hence
`diag(w) Âᴴ Â = n I`, whose diagonal entries give `w_a m = n`, and then `Â Âᴴ = m I`.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEightSteps

open scoped ComplexConjugate
open Matrix

section Twins

variable {C : Type} [Fintype C] [DecidableEq C]

open scoped Classical in
/-- The number of distinct rows of `A`. -/
noncomputable def distinctRows (A : Matrix C C ℂ) : ℕ := (Finset.univ.image A).card

open scoped Classical in
/-- The number of colours whose row is the row of `x`. -/
noncomputable def rowMultiplicity (A : Matrix C C ℂ) (x : C) : ℕ :=
  (Finset.univ.filter fun y => A y = A x).card

theorem norm_sq_one {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; norm_num

theorem conj_mul_self_one {z : ℂ} (h : ‖z‖ = 1) : conj z * z = 1 := by
  rw [mul_comm]; exact norm_sq_one h

/-- **Twins of a core** (Lemma 50.24). Let `A` be a symmetric matrix of order `n` whose entries
have absolute value one, whose first row (the row of `o`) consists of ones and whose rows are
pairwise orthogonal or equal, and let `m` be the number of its distinct rows. Then every row occurs
`n / m` times (`rowMultiplicity A x * m = n`), and for every choice `r` of one colour of each class
of equal rows (`m` colours with distinct rows) the matrix `A (r a) (r b)` of order `m` is symmetric
with pairwise orthogonal rows. -/
theorem twins_of_core (A : Matrix C C ℂ) (o : C) (hsymm : ∀ x y, A x y = A y x)
    (hnorm : ∀ x y, ‖A x y‖ = 1) (_hfirst : ∀ y, A o y = 1)
    (hrows : ∀ x y, (∑ z, A x z * conj (A y z) = 0) ∨ A x = A y) :
    (∀ x, rowMultiplicity A x * distinctRows A = Fintype.card C) ∧
      ∀ r : Fin (distinctRows A) → C, Function.Injective (fun a => A (r a)) →
        (∀ a b, A (r a) (r b) = A (r b) (r a)) ∧
          ∀ a b, a ≠ b → ∑ c, A (r a) (r c) * conj (A (r b) (r c)) = 0 := by
  classical
  set m := distinctRows A with hm
  set n := Fintype.card C with hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 0 < n := Fintype.card_pos_iff.2 ⟨o⟩
    exact_mod_cast this.ne'
  -- the facts for a choice of colours `r`
  have key : ∀ r : Fin m → C, Function.Injective (fun a => A (r a)) →
      (∀ a, rowMultiplicity A (r a) * m = n) ∧
        ∀ a b, a ≠ b → ∑ c, A (r a) (r c) * conj (A (r b) (r c)) = 0 := by
    intro r hr
    -- the rows of `r` are all the rows
    have hsurj : ∀ z, ∃ c, A z = A (r c) := by
      intro z
      have hsub : Finset.univ.image (fun a => A (r a)) ⊆ Finset.univ.image A := by
        intro v hv
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv
        exact Finset.mem_image.2 ⟨r a, Finset.mem_univ _, rfl⟩
      have hcard : (Finset.univ.image (fun a => A (r a))).card = (Finset.univ.image A).card := by
        rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin, hm, distinctRows]
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      have hz : A z ∈ Finset.univ.image A := Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩
      rw [← heq] at hz
      obtain ⟨c, _, hc⟩ := Finset.mem_image.1 hz
      exact ⟨c, hc.symm⟩
    choose g hg using hsurj
    have hgi : ∀ z c, g z = c ↔ A z = A (r c) := by
      intro z c
      constructor
      · rintro rfl; exact hg z
      · intro h; exact hr ((hg z).symm.trans h)
    set w : Fin m → ℕ := fun c => rowMultiplicity A (r c) with hw
    have hfib : ∀ c, (Finset.univ.filter fun z => g z = c).card = w c := by
      intro c
      simp only [hw, rowMultiplicity]
      congr 1
      ext z
      simp [hgi]
    -- columns are constant on classes
    have hcol : ∀ x z, A x z = A x (r (g z)) := by
      intro x z
      rw [hsymm x z, hg z, hsymm]
    -- the sums over colours
    have hsum : ∀ x y, ∑ z, A x z * conj (A y z) =
        ∑ c, (w c : ℂ) * (A x (r c) * conj (A y (r c))) := by
      intro x y
      rw [← Finset.sum_fiberwise Finset.univ g]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hfib c, ← nsmul_eq_mul]
      rw [← Finset.sum_const]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' : g z = c := (Finset.mem_filter.1 hz).2
      rw [hcol x z, hcol y z, hz']
    set Ah : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => A (r a) (r b) with hAh
    set W : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun c => (w c : ℂ) with hW
    have hprod : Ah * W * Ahᴴ = (n : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [hW, Matrix.mul_diagonal, Matrix.conjTranspose_apply, hAh, Matrix.of_apply,
        Complex.star_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      have h := hsum (r a) (r b)
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        have : ∑ z, A (r a) z * conj (A (r a) z) = n := by
          simp only [fun z => norm_sq_one (hnorm (r a) z), Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one, hn]
        rw [this] at h
        rw [h]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
      · simp only [hab, ite_false]
        have ho : ∑ z, A (r a) z * conj (A (r b) z) = 0 := by
          rcases hrows (r a) (r b) with h0 | h0
          · exact h0
          · exact absurd (hr h0) hab
        rw [ho] at h
        rw [h]
        refine Finset.sum_congr rfl fun c _ => ?_
        ring
    -- `diag(w) Âᴴ Â = n I`
    have hone : Ah * ((n : ℂ)⁻¹ • (W * Ahᴴ)) = 1 := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hprod, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    have hone' := mul_eq_one_comm.1 hone
    have hdiag : ∀ b, (w b : ℂ) * m = n := by
      intro b
      have h := congrFun (congrFun hone' b) b
      rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply_eq] at h
      simp only [hW, Matrix.diagonal_mul, Matrix.conjTranspose_apply, hAh, Matrix.of_apply,
        smul_eq_mul] at h
      have hs : ∑ x, (w b : ℂ) * star (A (r x) (r b)) * A (r x) (r b) = w b * m := by
        simp only [mul_assoc, Complex.star_def, fun x => conj_mul_self_one (hnorm (r x) (r b)),
          mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hs] at h
      field_simp at h
      linear_combination h
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · exact_mod_cast hdiag a
    · have h := hsum (r a) (r b)
      have ho : ∑ z, A (r a) z * conj (A (r b) z) = 0 := by
        rcases hrows (r a) (r b) with h0 | h0
        · exact h0
        · exact absurd (hr h0) hab
      have hm0 : (m : ℂ) ≠ 0 := by
        intro h0; have := hdiag a; rw [h0, mul_zero] at this; exact hn0 this.symm
      have hwc : ∀ c, (w c : ℂ) = n / m := fun c => by rw [← hdiag c]; field_simp
      simp only [hwc, ← Finset.mul_sum] at h
      rw [ho] at h
      have hnm : (n : ℂ) / m ≠ 0 := div_ne_zero hn0 hm0
      exact (mul_eq_zero.1 h.symm).resolve_left hnm
  -- a choice of colours exists
  obtain ⟨r, hr⟩ : ∃ r : Fin m → C, Function.Injective (fun a => A (r a)) := by
    let e := (Finset.univ.image A).equivFin
    have hmem : ∀ a : Fin m, ∃ x, A x = (e.symm a : C → ℂ) := fun a => by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.1 (e.symm a).2
      exact ⟨x, hx⟩
    choose r hr using hmem
    refine ⟨r, fun a b h => ?_⟩
    simp only [hr] at h
    exact e.symm.injective (Subtype.ext h)
  refine ⟨fun x => ?_, fun r' hr' => ⟨fun a b => hsymm _ _, (key r' hr').2⟩⟩
  have hx : A x ∈ Finset.univ.image A := Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  -- the class of `x` is the class of some `r c`
  have hsub : Finset.univ.image (fun a => A (r a)) = Finset.univ.image A := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_image.2 ⟨r a, Finset.mem_univ _, rfl⟩
    · rw [Finset.card_image_of_injective _ hr, Finset.card_univ, Fintype.card_fin, hm, distinctRows]
  rw [← hsub] at hx
  obtain ⟨c, _, hc⟩ := Finset.mem_image.1 hx
  have := (key r hr).1 c
  simp only [rowMultiplicity] at this ⊢
  rw [← hc]
  exact this

end Twins

end SymPlGH.Paper.OrderEightSteps
