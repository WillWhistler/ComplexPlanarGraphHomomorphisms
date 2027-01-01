module

public import SymPlGH.Evaluation.Odd.Selection.LoopPairCentre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre of a component of the comparison code in the loop basis (Lemma 15.17)

See Lemma 15.17.

With the live set common to the blocks, for the pair units `t^{ab}_g` of a pair `(a, b)`:

* `pairCentre_add`, `pairCentre_sub`: **the centre `pairCentre a b` is closed under sums and differences** (a subgroup
  of the live grades), the input `hsub` of `pairUnitL_gram_on`;
* `pairCentre_sub_pairLive`: it lies in the live grades of the pair;
* `pairUnit_central`: a pair unit of the centre commutes with every combination of the pair units;
* `coeff_eq_zero_of_central`: **a combination of the pair units commuting with every pair unit has no coefficient
  outside the centre**. So the centre of `J_{ab}` is the span of the pair units of `pairCentre a b`, and the centre
  projection `Z_J` is the sum of the rank-one projections onto them, which turns the diagram of F5 2 into
  `pairUnitL_gram_on` on `pairCentre a b` (`read_gram_sum`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace LoopSystem

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {L : StarSubalgebra ℂ (Matrix A.ι A.ι ℂ)}
  (hzero : ∀ x ∈ L, x ∈ A.part 0 → x ∈ Z.S)
  (hlive : ∀ a b g, loopSpace Z L a g ≠ ⊥ → loopSpace Z L b g ≠ ⊥)

include hlive in
theorem mem_pairLive_of_live {a b : Fin Z.r} {g : A.G} (hg : loopSpace Z L a g ≠ ⊥) : g ∈ pairLive Z L a b :=
  mem_pairLive.mpr ⟨hg, loopSpace_neg_ne_bot.mpr (hlive a b g hg)⟩

theorem mem_pairCentre {a b : Fin Z.r} {g : A.G} :
    g ∈ pairCentre Z L hzero a b ↔ loopSpace Z L a g ≠ ⊥ ∧
      ∀ h, loopSpace Z L a h ≠ ⊥ → pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b h =
        pairUnitL Z L hzero a b h * pairUnitL Z L hzero a b g := by
  classical
  unfold pairCentre
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

include hlive in
theorem pairCentre_sub_pairLive (a b : Fin Z.r) : pairCentre Z L hzero a b ⊆ pairLive Z L a b :=
  fun _ hg => mem_pairLive_of_live hlive (mem_pairCentre hzero |>.mp hg).1

/-- A pair unit is nonzero at a live grade. -/
theorem pairUnitL_ne_zero {a b : Fin Z.r} {g : A.G} (hg : g ∈ pairLive Z L a b) : pairUnitL Z L hzero a b g ≠ 0 := by
  rw [mem_pairLive] at hg
  unfold pairUnitL
  refine kronecker_ne_zero' (fun h0 => loopUnit_ne_zero hzero hg.1 ?_) (loopUnit_ne_zero hzero hg.2)
  rw [← transpose_transpose (loopUnit Z L hzero a g), h0, transpose_zero]

include hlive in
/-- **The centre is closed under sums.** -/
theorem pairCentre_add {a b : Fin Z.r} {g k : A.G} (hg : g ∈ pairCentre Z L hzero a b)
    (hk : k ∈ pairCentre Z L hzero a b) : g + k ∈ pairCentre Z L hzero a b := by
  rw [mem_pairCentre] at hg hk ⊢
  have hgl := mem_pairLive_of_live hlive (b := b) hg.1
  have hkl := mem_pairLive_of_live hlive (b := b) hk.1
  obtain ⟨c, hc, nc⟩ := pairUnitL_mul hzero hgl hkl
  have c0 : c ≠ 0 := fun h0 => by rw [h0, star_zero, zero_mul] at nc; exact zero_ne_one nc
  have e : pairUnitL Z L hzero a b (g + k) = c⁻¹ • (pairUnitL Z L hzero a b g * pairUnitL Z L hzero a b k) := by
    rw [hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
  refine ⟨loopSpace_add_ne_bot hzero hg.1 hk.1, fun h hh => ?_⟩
  rw [e, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  rw [Matrix.mul_assoc, hk.2 h hh, ← Matrix.mul_assoc, hg.2 h hh, Matrix.mul_assoc]

include hlive in
theorem pairCentre_nsmul {a b : Fin Z.r} {g : A.G} (hg : g ∈ pairCentre Z L hzero a b) :
    ∀ m : ℕ, (m + 1) • g ∈ pairCentre Z L hzero a b
  | 0 => by rw [zero_add, one_smul]; exact hg
  | m + 1 => by
    rw [add_smul, one_smul]
    exact pairCentre_add hzero hlive (pairCentre_nsmul hg m) hg

include hlive in
/-- **The centre is closed under differences.** -/
theorem pairCentre_sub {a b : Fin Z.r} {g k : A.G} (hg : g ∈ pairCentre Z L hzero a b)
    (hk : k ∈ pairCentre Z L hzero a b) : k - g ∈ pairCentre Z L hzero a b := by
  have hn := addOrderOf_pos g
  have e : k - g = k + (addOrderOf g - 1) • g := by
    have h1 : (addOrderOf g - 1) • g + g = 0 := by
      rw [← succ_nsmul, Nat.sub_add_cancel hn, addOrderOf_nsmul_eq_zero]
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left h1]
  rw [e]
  rcases Nat.eq_zero_or_pos (addOrderOf g - 1) with h0 | h0
  · rw [h0, zero_smul, add_zero]; exact hk
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt h0
    rw [hm, zero_add]
    exact pairCentre_add hzero hlive hk (pairCentre_nsmul hzero hlive hg m)

/-- A pair unit of the centre commutes with every combination of the pair units of the live grades. -/
theorem pairUnit_central {a b : Fin Z.r} {g : A.G} (hg : g ∈ pairCentre Z L hzero a b) (c : A.G → ℂ) :
    pairUnitL Z L hzero a b g * (∑ h ∈ pairLive Z L a b, c h • pairUnitL Z L hzero a b h) =
      (∑ h ∈ pairLive Z L a b, c h • pairUnitL Z L hzero a b h) * pairUnitL Z L hzero a b g := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, (mem_pairCentre hzero).mp hg |>.2 h (mem_pairLive.mp hh).1]

include hlive in
/-- **A combination of the pair units commuting with every pair unit has no coefficient outside the centre.** -/
theorem coeff_eq_zero_of_central {a b : Fin Z.r} (c : A.G → ℂ)
    (hc : ∀ k ∈ pairLive Z L a b, (∑ h ∈ pairLive Z L a b, c h • pairUnitL Z L hzero a b h) *
      pairUnitL Z L hzero a b k = pairUnitL Z L hzero a b k *
        (∑ h ∈ pairLive Z L a b, c h • pairUnitL Z L hzero a b h))
    {h₀ : A.G} (h₀l : h₀ ∈ pairLive Z L a b) (h₀c : h₀ ∉ pairCentre Z L hzero a b) : c h₀ = 0 := by
  classical
  have hnot : ∃ k, loopSpace Z L a k ≠ ⊥ ∧ pairUnitL Z L hzero a b h₀ * pairUnitL Z L hzero a b k ≠
      pairUnitL Z L hzero a b k * pairUnitL Z L hzero a b h₀ := by
    by_contra hcon
    refine h₀c ((mem_pairCentre hzero).mpr ⟨(mem_pairLive.mp h₀l).1, fun k hk => ?_⟩)
    by_contra hne
    exact hcon ⟨k, hk, hne⟩
  obtain ⟨k, hk, hne⟩ := hnot
  have hkl := mem_pairLive_of_live hlive (b := b) hk
  choose c₁ hc₁ _ using fun h (hh : h ∈ pairLive Z L a b) => pairUnitL_mul hzero hh hkl
  choose c₂ hc₂ _ using fun h (hh : h ∈ pairLive Z L a b) => pairUnitL_mul hzero hkl hh
  have e1 : (∑ h ∈ pairLive Z L a b, c h • pairUnitL Z L hzero a b h) * pairUnitL Z L hzero a b k =
      ∑ h ∈ (pairLive Z L a b).attach, (c h.1 * c₁ h.1 h.2) • pairUnitL Z L hzero a b (h.1 + k) := by
    rw [Matrix.sum_mul, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.smul_mul, hc₁ h.1 h.2, smul_smul]
  have e2 : pairUnitL Z L hzero a b k * (∑ h ∈ pairLive Z L a b, c h • pairUnitL Z L hzero a b h) =
      ∑ h ∈ (pairLive Z L a b).attach, (c h.1 * c₂ h.1 h.2) • pairUnitL Z L hzero a b (h.1 + k) := by
    rw [Matrix.mul_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.mul_smul, hc₂ h.1 h.2, smul_smul, add_comm k h.1]
  have hsum : ∑ h ∈ (pairLive Z L a b).attach, (c h.1 * (c₁ h.1 h.2 - c₂ h.1 h.2)) •
      pairUnitL Z L hzero a b (h.1 + k) = 0 := by
    have e3 : ∑ h ∈ (pairLive Z L a b).attach, (c h.1 * (c₁ h.1 h.2 - c₂ h.1 h.2)) •
        pairUnitL Z L hzero a b (h.1 + k) =
        (∑ h ∈ (pairLive Z L a b).attach, (c h.1 * c₁ h.1 h.2) • pairUnitL Z L hzero a b (h.1 + k)) -
          ∑ h ∈ (pairLive Z L a b).attach, (c h.1 * c₂ h.1 h.2) • pairUnitL Z L hzero a b (h.1 + k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [mul_sub, sub_smul]
    rw [e3, ← e1, ← e2, hc k hkl, sub_self]
  have hh0k : h₀ + k ∈ pairLive Z L a b := by
    have := pairLive_sub hzero (pairLive_sub hzero hkl (pairLive_sub hzero hkl hkl)) h₀l
    rwa [sub_self, zero_sub, sub_neg_eq_add] at this
  have htr := congrArg (fun M => ((pairUnitL Z L hzero a b (h₀ + k))ᴴ * M).trace) hsum
  simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, Matrix.mul_zero, trace_zero] at htr
  rw [Finset.sum_eq_single ⟨h₀, h₀l⟩] at htr
  · rw [trace_pairUnitL hzero hh0k, ite_eq_left rfl, smul_eq_mul] at htr
    have hd : c₁ h₀ h₀l - c₂ h₀ h₀l ≠ 0 := by
      intro e
      apply hne
      rw [hc₁ h₀ h₀l, hc₂ h₀ h₀l, sub_eq_zero.mp e, add_comm]
    have ht := trace_pairBlock_ne_zero (Z := Z) a b
    exact (mul_eq_zero.mp ((mul_eq_zero.mp htr).resolve_right ht)).resolve_right hd
  · intro h _ hne'
    rw [trace_pairUnitL hzero hh0k, ite_eq_right, smul_zero]
    intro e
    exact hne' (Subtype.ext (add_right_cancel e).symm)
  · intro hn; exact absurd (Finset.mem_attach _ _) hn

end LoopSystem

end SymPlGH.Evaluation.Odd.Selection
