module

public import SymPlGH.Evaluation.Odd.Selection.LoopPairGram

/-!
# The Gram of the product of the pair units on a subgroup of the live grades (Lemma 15.17)

See Lemma 15.17.

* `pairUnitL_gram_on`: **the Gram of the product restricted to the pair units of a set `S` of live grades closed under
  differences** (a subgroup, such as the centre of `J_{ab}` in the loop basis, `pairCentre`): `Σ_{g,h ∈ S} ⟨t_g t_h,
  t_k⟩ t_g t_h = Tr p_a Tr p_b · |S| · t_k` for `k ∈ S`. On the centre this is the value of the F5 2 diagram at the
  unit of `J_{ab}`, so one eigenvalue of that diagram makes `|pairCentre a b|` a scalar times the weights
  `Tr p_a Tr p_b`;
* `pairCentre_card_eq_of_weighted`: then (with the common live set) every centre has the size of the diagonal one, the
  input `hcent` of `hcomm_of_pairCentre`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace LoopSystem

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)}
  (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S)

/-- **The Gram of the product on the pair units of a subgroup of the live grades** (Lemma 15.17). -/
theorem pairUnitL_gram_on {a b : Fin Z.r} {S : Finset A.G} (hS : S ⊆ pairLive Z L a b)
    (hsub : ∀ g ∈ S, ∀ k ∈ S, k - g ∈ S) {k : A.G} (hk : k ∈ S) :
    ∑ g ∈ S, ∑ h ∈ S,
        ((pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h)ᴴ * pairUnitL Z L hzero a b k).trace •
          (pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h) =
      ((Z.p a).trace * (Z.p b).trace * (S.card : ℂ)) • pairUnitL Z L hzero a b k := by
  have hterm : ∀ g ∈ S, ∀ h ∈ S,
      ((pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h)ᴴ * pairUnitL Z L hzero a b k).trace •
          (pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h) =
        if g + h = k then ((Z.p a).trace * (Z.p b).trace) • pairUnitL Z L hzero a b k else 0 := by
    intro g hg' h hh'
    have hg := hS hg'
    have hh := hS hh'
    obtain ⟨cl, hcl, ncl⟩ := pairUnitL_mul hzero hg hh
    have hgh : g + h ∈ pairLive Z L a b := by
      have := pairLive_sub hzero (pairLive_sub hzero hh (show (0 : A.G) ∈ pairLive Z L a b from ?_)) hg
      · rwa [zero_sub, sub_neg_eq_add] at this
      · have h0 := pairLive_sub hzero hg hg
        rwa [sub_self] at h0
    rw [hcl, conjTranspose_smul, Matrix.smul_mul, trace_smul, trace_pairUnitL hzero hgh]
    split_ifs with e
    · subst e
      rw [smul_eq_mul, smul_smul]
      congr 1
      calc star cl * ((Z.p a).trace * (Z.p b).trace) * cl = (star cl * cl) * ((Z.p a).trace * (Z.p b).trace) := by
            ring
        _ = _ := by rw [ncl, one_mul]
    · rw [smul_zero, zero_smul]
  rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun h hh => hterm g hg h hh]
  have hinner : ∀ g ∈ S, (∑ h ∈ S,
      if g + h = k then ((Z.p a).trace * (Z.p b).trace) • pairUnitL Z L hzero a b k else 0) =
        ((Z.p a).trace * (Z.p b).trace) • pairUnitL Z L hzero a b k := by
    intro g hg
    rw [Finset.sum_eq_single (k - g)]
    · split_ifs with e
      · rfl
      · exact absurd (by abel) e
    · intro h _ hne
      split_ifs with e
      · exact absurd (by rw [← e]; abel) hne
      · rfl
    · intro hn
      exact absurd (hsub g hg k hk) hn
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  ring


/-- A number at most two others whose square is their product equals the first of them, the second being positive. -/
theorem eq_of_sq_eq_mul_of_le {x y z : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hxz : x ≤ z) (hz : 0 < z)
    (h : x ^ 2 = y * z) : x = y := by
  by_contra hne
  have lt : x < y := lt_of_le_of_ne hxy hne
  have : x ^ 2 < y * z :=
    calc x ^ 2 = x * x := sq x
      _ ≤ x * z := mul_le_mul_of_nonneg_left hxz hx
      _ < y * z := mul_lt_mul_of_pos_right lt hz
  exact absurd h (ne_of_lt this)

open Classical in
/-- **The centres have the size of the diagonal ones when their sizes are one scalar times positive weights of the two
blocks** (the centre diagram in the proof of Lemma 15.17 having one eigenvalue, read with the weights
`Tr p_a Tr p_b`), given the common live set. -/
theorem pairCentre_card_eq_of_weighted (hlive : ∀ a b g, loopSpace Z L a g ≠ ⊥ → loopSpace Z L b g ≠ ⊥)
    {w : Fin Z.r → ℝ} (hw : ∀ a, 0 < w a) {ρ : ℝ}
    (hρ : ∀ a b, ((pairCentre Z L hzero a b).card : ℝ) = ρ * w a * w b) (a b : Fin Z.r) :
    (pairCentre Z L hzero a b).card = (pairCentre Z L hzero a a).card := by
  have hsub : ∀ c d, pairCentre Z L hzero c d ⊆ Finset.univ.filter fun g : A.G => loopSpace Z L c g ≠ ⊥ := by
    intro c d k hk
    unfold pairCentre at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1
  have hlv : (Finset.univ.filter fun g : A.G => loopSpace Z L a g ≠ ⊥) =
      Finset.univ.filter fun g : A.G => loopSpace Z L b g ≠ ⊥ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hlive a b g, hlive b a g⟩
  have r1 : ((pairCentre Z L hzero a b).card : ℝ) ≤ (pairCentre Z L hzero a a).card := by
    rw [pairCentre_self]; exact_mod_cast Finset.card_le_card (hsub a b)
  have r2 : ((pairCentre Z L hzero a b).card : ℝ) ≤ (pairCentre Z L hzero b b).card := by
    rw [pairCentre_self, ← hlv]; exact_mod_cast Finset.card_le_card (hsub a b)
  have hsq : ((pairCentre Z L hzero a b).card : ℝ) ^ 2 =
      ((pairCentre Z L hzero a a).card : ℝ) * ((pairCentre Z L hzero b b).card : ℝ) := by
    rw [hρ a b, hρ a a, hρ b b]; ring
  rcases eq_or_lt_of_le (Nat.cast_nonneg (pairCentre Z L hzero b b).card : (0 : ℝ) ≤ _) with h0 | h0
  · have hρ0 : ρ = 0 := by
      have e := hρ b b
      rw [← h0] at e
      have := mul_pos (hw b) (hw b)
      nlinarith
    have e1 := hρ a b
    have e2 := hρ a a
    rw [hρ0, zero_mul, zero_mul] at e1 e2
    exact_mod_cast e1.trans e2.symm
  · exact_mod_cast eq_of_sq_eq_mul_of_le (Nat.cast_nonneg _) r1 r2 h0 hsq

end LoopSystem

end SymPlGH.Evaluation.Odd.Selection
