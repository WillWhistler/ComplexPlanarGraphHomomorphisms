module

public import SymPlGH.Hardness.Ordinary.Chart.Saturation

/-!
# Pumps among nonnegative endpoints

Lemma 34.2 (a flat nonnegative positive semidefinite
binary has ratio one) and Lemma 34.4 (for nonnegative positive semidefinite matrices of
diagonal one, twins are the pairs with entry one).

* `sameRow_iff_entry_eq`: for a positive semidefinite matrix of constant
  diagonal `c`, two rows are equal exactly when their common entry is `c`;
* `NonnegEndpoint.not_flat`: an endpoint with `e ≥ 1` is not a scaled
  idempotent, hence a pump (`NonnegEndpoint.isPump`);
* `NonnegEndpoint.one_le_e`: an endpoint that is a pump has `e ≥ 1`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly SymPlGH.TwoSorted SymPlGH.Core SymPlGH.FiniteType
open scoped BigOperators Matrix

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Twins of a positive semidefinite matrix of constant diagonal are the
pairs whose entry is the diagonal value. -/
theorem sameRow_iff_entry_eq {Y : Matrix C C ℝ} (psd : Y.PosSemidef) {c : ℝ}
    (diag : ∀ a, Y a a = c) (a b : C) : Y a = Y b ↔ Y a b = c := by
  constructor
  · intro h; rw [h, diag]
  · intro hab
    let x : C → ℝ := Pi.single a 1 - Pi.single b 1
    have hsymm : Y b a = Y a b := psd_symm psd a b
    have hY : ∀ w, (Y *ᵥ x) w = Y w a - Y w b := by
      intro w
      simp only [x, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one]
      rfl
    have hq : star x ⬝ᵥ Y *ᵥ x = 0 := by
      simp only [star_trivial, dotProduct, hY]
      simp only [x, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [diag, diag, hsymm, hab]; ring
    have hz := (psd.dotProduct_mulVec_zero_iff).mp hq
    funext w
    have := congrFun hz w
    rw [hY, Pi.zero_apply, sub_eq_zero] at this
    rw [psd_symm psd a w, psd_symm psd b w] at this
    exact this

namespace NonnegEndpoint

variable {Y : Matrix C C ℝ} (E : NonnegEndpoint Y)

include E in
/-- Rows in one quotient fibre are the twins. -/
theorem exists_quotient_fibres :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (Q : Matrix B B ℝ) (part : C → B),
      Function.Surjective part ∧ Q.PosDef ∧ Y = Q.submatrix part part ∧
        ∀ a b, part a = part b ↔ Y a = Y b := by
  classical
  obtain ⟨B, hB, Q, part, hsurj, hQ, hY⟩ := E.quotient
  refine ⟨B, hB, inferInstance, Q, part, hsurj, hQ, hY, fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hY]; funext w; simp [Matrix.submatrix_apply, h]
  · by_contra hne
    let x : B → ℝ := Pi.single (part a) 1 - Pi.single (part b) 1
    have hx : x ≠ 0 := by
      intro h0
      have := congrFun h0 (part a)
      simp [x, Ne.symm hne] at this
    have hQx : Q *ᵥ x = 0 := by
      funext β
      obtain ⟨w, rfl⟩ := hsurj β
      have e := congrFun h w
      rw [hY] at e
      simp only [Matrix.submatrix_apply] at e
      simp only [x, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single_one, Pi.zero_apply]
      change Q (part w) (part a) - Q (part w) (part b) = 0
      have hs1 := congrFun (congrFun hQ.isHermitian (part w)) (part a)
      have hs2 := congrFun (congrFun hQ.isHermitian (part w)) (part b)
      simp only [Matrix.conjTranspose_apply, star_trivial] at hs1 hs2
      rw [← hs1, ← hs2, e, sub_self]
    have := hQ.dotProduct_mulVec_pos hx
    rw [hQx, dotProduct_zero] at this
    exact lt_irrefl _ this

/-- **An endpoint with `e ≥ 1` is not flat**: it is not a scaled
idempotent. -/
theorem not_flat [Nonempty C] (he : 1 ≤ E.e) : ¬ ∃ s : ℝ, Y * Y = s • Y := by
  classical
  rintro ⟨s, hs⟩
  obtain ⟨B, hB, hBd, Q, part, hsurj, hQ, hY, hfib⟩ := exists_quotient_fibres E
  -- a non-twin pair in one support component
  obtain ⟨a⟩ := ‹Nonempty C›
  let c0 : Fin E.e := ⟨0, he⟩
  obtain ⟨b, hab, hφ⟩ := E.φ_onto a (Function.update (E.φ a) c0 (E.φ a c0 + 1))
  have hne : E.φ b ≠ E.φ a := by
    intro h
    have := congrFun h c0
    rw [hφ, Function.update_self] at this
    simp at this
  have hnt : part a ≠ part b := by
    intro h
    have := ((E.twin_iff a b).mp ((hfib a b).mp h)).2
    exact hne this.symm
  have hYab : Y a b ≠ 0 := (E.supp_iff a b).mpr hab
  -- `t Q² = s Q`
  have hfibre_card : ∀ β, (Finset.univ.filter fun w => part w = β).card = E.t := by
    intro β
    obtain ⟨w0, rfl⟩ := hsurj β
    rw [← E.twin_width w0, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfib w w0]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hsq : ∀ a b, (E.t : ℝ) * (Q * Q) (part a) (part b) = s * Q (part a) (part b) := by
    intro a b
    have e := congrFun (congrFun hs a) b
    rw [hY] at e
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at e
    rw [← e, Matrix.mul_apply, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := part) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun β _ => ?_
    have : ∀ w ∈ Finset.univ.filter (fun w => part w = β),
        Q (part a) (part w) * Q (part w) (part b) = Q (part a) β * Q β (part b) := by
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hfibre_card, nsmul_eq_mul]
  have hQQ : (E.t : ℝ) • (Q * Q) = s • Q := by
    ext β γ
    obtain ⟨a', rfl⟩ := hsurj β
    obtain ⟨b', rfl⟩ := hsurj γ
    simpa [Matrix.smul_apply] using hsq a' b'
  -- `Q` is invertible, so `t Q = s I`
  have hunit : IsUnit Q := hQ.isUnit
  have hQ1 : (E.t : ℝ) • Q = s • (1 : Matrix B B ℝ) := by
    have h1 : Q * ((E.t : ℝ) • Q) = Q * (s • 1) := by
      rw [Matrix.mul_smul, hQQ, Matrix.mul_smul, Matrix.mul_one]
    have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hunit
    have h2 := congrArg (fun M => Q⁻¹ * M) h1
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul] using h2
  have := congrFun (congrFun hQ1 (part a)) (part b)
  simp only [Matrix.smul_apply, Matrix.one_apply, hnt, ↓reduceIte, smul_eq_mul, mul_zero] at this
  have ht : (E.t : ℝ) ≠ 0 := by exact_mod_cast E.t_pos.ne'
  have hQab : Q (part a) (part b) = 0 := (mul_eq_zero.mp this).resolve_left ht
  apply hYab
  rw [hY]; exact hQab

/-- An endpoint with `e ≥ 1` is a pump. -/
theorem isPump [Nonempty C] (nn : ∀ a b, 0 ≤ Y a b) (psd : Y.PosSemidef) (he : 1 ≤ E.e) : IsPump Y :=
  (isPump_iff nn psd).mpr (E.not_flat he)

/-- An endpoint that is a pump has `e ≥ 1`: with `e = 0` it is `c` times
the indicator of its support, with classes of `t` colours. -/
theorem one_le_e (nn : ∀ a b, 0 ≤ Y a b) (psd : Y.PosSemidef) (hpump : IsPump Y) : 1 ≤ E.e := by
  classical
  by_contra h0
  have he : E.e = 0 := by omega
  apply (isPump_iff nn psd).mp hpump
  have hent : ∀ a b, Y a b = if E.supp.r a b then E.c else 0 := by
    intro a b
    split_ifs with hab
    · rw [E.form a b hab]
      unfold isingEntry
      have : IsEmpty (Fin E.e) := by rw [he]; infer_instance
      simp
    · by_contra hne; exact hab ((E.supp_iff a b).mp hne)
  have hwidth : ∀ a, (Finset.univ.filter fun w => E.supp.r a w).card = E.t := by
    intro a
    have := E.supp_width a
    rw [he, pow_zero, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    rw [← this]
    congr 1; ext w; simp [E.supp_iff]
  refine ⟨E.c * E.t, ?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hent]
  by_cases hab : E.supp.r a b
  · have : ∀ w, ((if E.supp.r a w then E.c else 0) * if E.supp.r w b then E.c else 0) =
        if E.supp.r a w then E.c * E.c else 0 := by
      intro w
      by_cases haw : E.supp.r a w
      · have hwb : E.supp.r w b := E.supp.trans (E.supp.symm haw) hab
        simp [haw, hwb]
      · simp [haw]
    rw [Finset.sum_congr rfl fun w _ => this w, ← Finset.sum_filter, Finset.sum_const, hwidth,
      nsmul_eq_mul]
    simp only [hab, ↓reduceIte]
    ring
  · simp only [hab, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases haw : E.supp.r a w
    · have hwb : ¬ E.supp.r w b := fun hwb => hab (E.supp.trans haw hwb)
      simp [hwb]
    · simp [haw]

end NonnegEndpoint

end SymPlGH.Hardness.Ordinary
