module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairInduction
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotRead

/-!
# Expectations of operators of the rest of a word

See Section 15.

On a word whose first `2M` positions carry pairs, an operator `Y` of the rest acts on the word by the
iterated graded tail action `ThM M u Y` (`ThM`); a graded embedding at the position `2M + r` is the
iterated action of the graded embedding at `r` of the rest (`embedH_ThM`). For a product vector
`Ψ = (∏ φ_m) · χ` and every even `Y`, `⟨Ψ, ThM(Y) Ψ⟩ = N ⟨χ, Y χ⟩` with one constant `N`
(`expect_ThM`); hence the modulus property passes from `Ψ` to `χ` (`modulus_of_ThM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

namespace SlotAlg

open Matrix
open GradedDensity (SpinIdx idxList tot)
open scoped ComplexOrder

variable {S : SiteAlphabet}

/-- The iterated graded action of an operator of the rest of a word. -/
def ThM : (M : ℕ) → (u : List (Fin S.types)) →
    Matrix (SpinIdx S (restW M u)) (SpinIdx S (restW M u)) ℂ → Matrix (SpinIdx S u) (SpinIdx S u) ℂ
  | 0, _, Y => Y
  | M + 1, f :: g :: v, Y => Θ f g (ThM M v Y)
  | _ + 1, [], Y => Y
  | _ + 1, [_], _ => 1

/-- The rest transport is multiplicative. -/
theorem ThM_mul : ∀ (M : ℕ) (u : List (Fin S.types)), 2 * M ≤ u.length →
    ∀ Y Y' : Matrix (SpinIdx S (restW M u)) (SpinIdx S (restW M u)) ℂ,
      ThM M u (Y * Y') = ThM M u Y * ThM M u Y'
  | 0, _, _, _, _ => rfl
  | M + 1, [], h, _, _ => by simp at h
  | M + 1, [_], h, _, _ => by simp at h; omega
  | M + 1, f :: g :: v, h, Y, Y' => by
    revert Y Y'
    change ∀ Y Y' : Matrix (SpinIdx S (restW M v)) (SpinIdx S (restW M v)) ℂ,
      Θ f g (ThM M v (Y * Y')) = Θ f g (ThM M v Y) * Θ f g (ThM M v Y')
    intro Y Y'
    rw [ThM_mul M v (by simp at h; omega), Θ_mul]

/-- The rest transport fixes the identity. -/
theorem ThM_one : ∀ (M : ℕ) (u : List (Fin S.types)), 2 * M ≤ u.length → ThM M u 1 = 1
  | 0, _, _ => rfl
  | M + 1, [], h => by simp at h
  | M + 1, [_], h => by simp at h; omega
  | M + 1, f :: g :: v, h => by
    change Θ f g (ThM M v 1) = 1
    rw [ThM_one M v (by simp at h; omega)]
    exact (ΘAlg f g v).map_one

/-- Extending an operator on the rest of a word by the identity on the first `2M` slots preserves
    homogeneity of each parity. -/
theorem ThM_isHom : ∀ (M : ℕ) (u : List (Fin S.types)), 2 * M ≤ u.length →
    ∀ {Y : Matrix (SpinIdx S (restW M u)) (SpinIdx S (restW M u)) ℂ} {e : ZMod 2},
      Algebra.Super.IsHom (totP (restW M u)) e Y → Algebra.Super.IsHom (totP u) e (ThM M u Y)
  | 0, _, _, _, _, hY => hY
  | M + 1, [], h, _, _, _ => by simp at h
  | M + 1, [_], h, _, _, _ => by simp at h; omega
  | M + 1, f :: g :: v, h, Y, e, hY => by
    revert Y
    change ∀ Y : Matrix (SpinIdx S (restW M v)) (SpinIdx S (restW M v)) ℂ,
      Algebra.Super.IsHom (totP (restW M v)) e Y →
        Algebra.Super.IsHom (totP (f :: g :: v)) e (Θ f g (ThM M v Y))
    intro Y hY
    have ih := ThM_isHom M v (by simp at h; omega) hY
    apply isHom_of_conj
    change wordGrading (f :: g :: v) * Θ f g (ThM M v Y) * wordGrading (f :: g :: v) = _
    rw [grading_Θ]
    change Θ f g (Algebra.Super.gradingOp (totP v) * ThM M v Y * Algebra.Super.gradingOp (totP v)) = _
    rw [ih.conj]
    exact map_smul (ΘAlg f g v) _ _

/-- Slot homogeneity on the rest of a word after `2M` slots is slot homogeneity on the whole word,
    shifted by `2M`. -/
theorem slotHomAt_rest : ∀ (M : ℕ) (u : List (Fin S.types)) {r : ℕ} {e : ZMod 2} {y : ℕ → ℕ → ℂ},
    SlotHomAt (restW M u) r e y → SlotHomAt u (2 * M + r) e y
  | 0, _, r, _, _, h => by simp only [mul_zero, zero_add]; exact h
  | M + 1, [], r, _, _, ⟨h, _⟩ => absurd h (by simp [restW])
  | M + 1, [_], r, _, _, ⟨h, _⟩ => absurd h (by simp [restW])
  | M + 1, f :: g :: v, r, e, y, h => by
    have := slotHomAt_rest M v h
    rw [show 2 * (M + 1) + r = 2 * M + r + 2 by ring]
    exact slotHomAt_two.mpr this

/-- **A graded embedding in the rest, read on the word.** -/
theorem embedH_ThM : ∀ (M : ℕ) (u : List (Fin S.types)) {r : ℕ} {e : ZMod 2} {y : ℕ → ℕ → ℂ},
    SlotHomAt (restW M u) r e y →
      embedH u (2 * M + r) e y = ThM M u (embedH (restW M u) r e y)
  | 0, _, r, _, _, _ => by simp only [ThM, mul_zero, zero_add]; rfl
  | M + 1, [], r, _, _, ⟨h, _⟩ => absurd h (by simp [restW])
  | M + 1, [_], r, _, _, ⟨h, _⟩ => absurd h (by simp [restW])
  | M + 1, f :: g :: v, r, e, y, h => by
    revert h
    change SlotHomAt (restW M v) r e y →
      embedH (f :: g :: v) (2 * (M + 1) + r) e y = Θ f g (ThM M v (embedH (restW M v) r e y))
    intro h
    have hv := slotHomAt_rest M v h
    rw [show 2 * (M + 1) + r = 2 * M + r + 2 by ring, embedH_two hv.1 hv.2, embedH_ThM M v h]

/-- The expectation of `Tl f g Z` in a product vector is the squared norm of the front factor times
    the expectation of `Z` in the rest. -/
theorem dot_Tl {f g : Fin S.types} {v : List (Fin S.types)} {Ψ : SpinIdx S (f :: g :: v) → ℂ}
    {φ : FrontIdx S f g → ℂ} {χ : SpinIdx S v → ℂ} (hprod : ∀ a, Ψ a = φ (a.1, a.2.1) * χ a.2.2)
    (Z : Matrix (SpinIdx S v) (SpinIdx S v) ℂ) :
    star Ψ ⬝ᵥ (Tl f g Z *ᵥ Ψ) = (∑ p : FrontIdx S f g, star (φ p) * φ p) * (star χ ⬝ᵥ (Z *ᵥ χ)) := by
  have e : ∀ a : SpinIdx S (f :: g :: v), (fun z => Ψ (a.1, (a.2.1, z))) = φ (a.1, a.2.1) • χ := by
    intro a; funext z; rw [hprod]; rfl
  have hT : ∀ a : SpinIdx S (f :: g :: v), (Tl f g Z *ᵥ Ψ) a = φ (a.1, a.2.1) * (Z *ᵥ χ) a.2.2 := by
    intro a; rw [Tl_mulVec, e a, mulVec_smul]; rfl
  unfold dotProduct
  simp only [Pi.star_apply, hT, hprod, star_mul]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.prodAssoc _ _ _).symm _ _ fun a => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  ring

/-- **Expectations of even operators of the rest.** -/
theorem expect_ThM : ∀ (M : ℕ) (u : List (Fin S.types)), 2 * M ≤ u.length →
    ∀ (Ψ : SpinIdx S u → ℂ) (Φ : Fin M → ℕ → ℕ → ℂ) (χ : SpinIdx S (restW M u) → ℂ),
    (∀ a, Ψ a = (∏ m : Fin M, Φ m ((idxList a).getD (2 * (m : ℕ)) 0)
      ((idxList a).getD (2 * (m : ℕ) + 1) 0)) * χ (restIdx M u a)) →
    ∃ N : ℂ, ∀ Y : Matrix (SpinIdx S (restW M u)) (SpinIdx S (restW M u)) ℂ,
      Algebra.Super.IsHom (totP (restW M u)) 0 Y →
        star Ψ ⬝ᵥ (ThM M u Y *ᵥ Ψ) = N * (star χ ⬝ᵥ (Y *ᵥ χ))
  | 0, u, _, Ψ, Φ, χ, hprod => by
    refine ⟨1, fun Y _ => ?_⟩
    have : Ψ = χ := by funext a; rw [hprod]; simp [restIdx]
    subst this; rw [one_mul]; rfl
  | M + 1, [], h, _, _, _, _ => by simp at h
  | M + 1, [_], h, _, _, _, _ => by simp at h; omega
  | M + 1, f :: g :: v, h, Ψ, Φ, χ, hprod => by
    revert χ
    change ∀ χ : SpinIdx S (restW M v) → ℂ, (∀ a, Ψ a = (∏ m : Fin (M + 1), Φ m
      ((idxList a).getD (2 * (m : ℕ)) 0) ((idxList a).getD (2 * (m : ℕ) + 1) 0)) * χ (restIdx M v a.2.2)) →
      ∃ N : ℂ, ∀ Y : Matrix (SpinIdx S (restW M v)) (SpinIdx S (restW M v)) ℂ,
        Algebra.Super.IsHom (totP (restW M v)) 0 Y →
          star Ψ ⬝ᵥ (Θ f g (ThM M v Y) *ᵥ Ψ) = N * (star χ ⬝ᵥ (Y *ᵥ χ))
    intro χ hprod
    set Ψv : SpinIdx S v → ℂ := fun b => (∏ j : Fin M, Φ j.succ ((idxList b).getD (2 * (j : ℕ)) 0)
      ((idxList b).getD (2 * (j : ℕ) + 1) 0)) * χ (restIdx M v b)
    set φ : FrontIdx S f g → ℂ := fun p => Φ 0 p.1.val p.2.val
    have hprod' : ∀ a, Ψ a = φ (a.1, a.2.1) * Ψv a.2.2 := by
      intro a
      rw [hprod, Fin.prod_univ_succ, mul_assoc]
      refine congrArg (HMul.hMul _) ?_
      rfl
    obtain ⟨N, hN⟩ := expect_ThM M v (by simp at h; omega) Ψv (fun j => Φ j.succ) χ (fun b => rfl)
    refine ⟨(∑ p : FrontIdx S f g, star (φ p) * φ p) * N, fun Y hY => ?_⟩
    rw [Θ_even (ThM_isHom M v (by simp at h; omega) hY), dot_Tl hprod', hN Y hY, mul_assoc]

/-- **The modulus property passes from the word to the rest.** -/
theorem modulus_of_ThM {M : ℕ} {u : List (Fin S.types)} {Ψ : SpinIdx S u → ℂ}
    {χ : SpinIdx S (restW M u) → ℂ} {N : ℂ} (hΨ : Ψ ≠ 0)
    (hN : ∀ Y : Matrix (SpinIdx S (restW M u)) (SpinIdx S (restW M u)) ℂ,
      Algebra.Super.IsHom (totP (restW M u)) 0 Y →
        star Ψ ⬝ᵥ (ThM M u Y *ᵥ Ψ) = N * (star χ ⬝ᵥ (Y *ᵥ χ)))
    (h1 : ThM M u 1 = 1) {Y : Matrix (SpinIdx S (restW M u)) (SpinIdx S (restW M u)) ℂ}
    (hY : Algebra.Super.IsHom (totP (restW M u)) 0 Y)
    (hmod : ModulusZeroOrNorm Ψ (ThM M u Y)) : ModulusZeroOrNorm χ Y := by
  have hn1 := hN 1 Algebra.Super.isHom_one
  rw [h1, one_mulVec, one_mulVec] at hn1
  have hΨn : star Ψ ⬝ᵥ Ψ ≠ 0 := by
    intro h0
    apply hΨ
    exact dotProduct_star_self_eq_zero.mp h0
  have hN0 : N ≠ 0 := by rintro rfl; rw [zero_mul] at hn1; exact hΨn hn1
  unfold ModulusZeroOrNorm at hmod ⊢
  rw [hN Y hY, hn1, norm_mul, norm_mul] at hmod
  have hNn : ‖N‖ ≠ 0 := norm_ne_zero_iff.mpr hN0
  rcases hmod with h | h
  · left; exact (mul_eq_zero.mp h).resolve_left hNn
  · right; exact mul_left_cancel₀ hNn h

end SlotAlg

end Structure

end SymPlGH.Evaluation.Odd.Overlap
