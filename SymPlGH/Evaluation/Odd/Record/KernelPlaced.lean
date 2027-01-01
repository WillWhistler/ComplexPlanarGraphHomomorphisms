module

public import SymPlGH.Evaluation.Odd.Record.KernelWord

/-!
# Placed states in the rank of the kernel test

Theorem 15.22.

A state placed by a map whose rank is four times the position plus a copy index keeps its Koszul exponent
(`kzR_placed`); the cross terms of two placed states are the low form of their parity functions plus the diagonal
terms of the positions where the copy of the second state comes before the copy of the first (`crossRk_placed`); and
the coordinates of a placed block list are those of the block list at the letters read through the placement, with
the parity of its twisted sites (`placed_prod`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelLists

open SymPlGH.Evaluation.Odd.Overlap Koszul KernelSign Twist Tests
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable (q : ℕ → ZMod 2) (rk : ℕ → ℕ)

/-- **A state placed in the rank of the kernel test keeps its Koszul exponent.** -/
theorem kzR_placed (f cp : ℕ → ℕ) (q' : ℕ → ZMod 2) {l : List ℕ} (hrk : ∀ x ∈ l, rk (f x) = 4 * x + cp x)
    (hcp : ∀ x ∈ l, cp x < 4) (hq : ∀ x ∈ l, q (f x) = q' x) :
    kzR (fun a b => rk a < rk b) q (l.map f) = kz q' l :=
  kzR_map_of_iff q rk f q' hq fun x hx y hy => by
    rw [hrk x hx, hrk y hy]
    have := hcp x hx
    have := hcp y hy
    rcases lt_trichotomy x y with h | rfl | h <;> omega

/-- **The cross terms of two placed states** in the rank of the kernel test. -/
theorem crossRk_placed (n : ℕ) (f₁ f₂ cp₁ cp₂ : ℕ → ℕ) {l₁ l₂ : List ℕ} (nd₁ : l₁.Nodup) (nd₂ : l₂.Nodup)
    (lt₁ : ∀ x ∈ l₁, x < n) (lt₂ : ∀ x ∈ l₂, x < n)
    (hrk₁ : ∀ x ∈ l₁, rk (f₁ x) = 4 * x + cp₁ x) (hrk₂ : ∀ x ∈ l₂, rk (f₂ x) = 4 * x + cp₂ x)
    (hcp₁ : ∀ x ∈ l₁, cp₁ x < 4) (hcp₂ : ∀ x ∈ l₂, cp₂ x < 4) :
    crossRk q rk (l₁.map f₁) (l₂.map f₂) =
      lowForm n (fun x => if x ∈ l₁ then q (f₁ x) else 0) (fun x => if x ∈ l₂ then q (f₂ x) else 0) +
        ∑ x ∈ Finset.range n, if x ∈ l₁ ∧ x ∈ l₂ ∧ cp₂ x < cp₁ x then q (f₁ x) * q (f₂ x) else 0 := by
  classical
  unfold lowForm
  rw [crossRk_map, list_sum_eq_sum_range n nd₁ lt₁, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases h1 : x ∈ l₁
  · simp only [h1, ↓reduceIte, true_and]
    rw [list_sum_eq_sum_range n nd₂ lt₂]
    have hdiag : (if x ∈ l₂ ∧ cp₂ x < cp₁ x then q (f₁ x) * q (f₂ x) else 0) =
        ∑ y ∈ Finset.range n, if y = x ∧ y ∈ l₂ ∧ cp₂ y < cp₁ x then q (f₁ x) * q (f₂ y) else 0 := by
      rw [Finset.sum_eq_single x (fun y _ hne => by simp [hne]) (fun h => absurd hx h)]
      simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h2 : y ∈ l₂
    · have r₁ := hrk₁ x h1
      have r₂ := hrk₂ y h2
      have c₁ := hcp₁ x h1
      have c₂ := hcp₂ y h2
      rcases lt_trichotomy y x with h | rfl | h
      · have : rk (f₂ y) < rk (f₁ x) := by omega
        simp [h2, h, this, h.ne]
      · by_cases h3 : cp₂ y < cp₁ y
        · have : rk (f₂ y) < rk (f₁ y) := by omega
          simp [h2, h3, this]
        · have : ¬ rk (f₂ y) < rk (f₁ y) := by omega
          simp [h2, h3, this]
      · have : ¬ rk (f₂ y) < rk (f₁ x) := by omega
        simp [h2, h.ne', not_lt.mpr h.le, this]
    · simp [h2]
  · simp [h1]

variable {L' : ExactFieldPresentation} {S : SiteAlphabet} (sp : SpinorList L' S)

/-- **The coordinates of a placed block list** with complex coordinates: the coordinates of the block list at the
letters read through the placement, times the parity of the twisted sites. -/
theorem placed_prod (cf : Fin sp.size → List ℕ → ℂ) (τ : ℕ → Bool) (f : ℕ → ℕ) {u : List (Fin S.types)}
    {bl : List (Block sp.size)} (fit : BlocksFit sp u bl) {Z z : List ℕ}
    (hZ : ∀ p ∈ positions bl, Z.getD (f p) 0 = z.getD p 0) :
    ((bl.map (placeBlock sp τ f)).map fun β => twistCoeffC sp cf β.1 (β.2.map fun p => Z.getD p 0)).prod =
      sgn ℂ ((positions bl).map fun p => if τ p then parL u z p else 0).sum *
        (bl.map fun β => cf β.1 (β.2.map fun p => z.getD p 0)).prod := by
  have hcoeff : ∀ β ∈ bl, twistCoeffC sp cf (placeBlock sp τ f β).1
      ((placeBlock sp τ f β).2.map fun p => Z.getD p 0) =
      sgn ℂ ((β.2.map fun p => if τ p then parL u z p else 0).sum) * cf β.1 (β.2.map fun p => z.getD p 0) := by
    intro β hβ
    have hl : (β.2.map f).map (fun p => Z.getD p 0) = β.2.map fun p => z.getD p 0 := by
      rw [List.map_map]
      refine List.map_congr_left fun p hp => ?_
      exact hZ p (List.mem_flatMap.mpr ⟨β, hβ, hp⟩)
    simp only [placeBlock]
    rw [hl, twistCoeffC_tIdx, twistExp_block u τ _ β.2 _ (fit.2 β hβ)]
  rw [List.map_map, List.map_congr_left (f := (fun β : Block (twistSpinors sp).size =>
      twistCoeffC sp cf β.1 (β.2.map fun p => Z.getD p 0)) ∘ placeBlock sp τ f) (fun β hβ => hcoeff β hβ),
    List.prod_map_mul, prod_sgnC, ← sum_positions bl]

end KernelLists

end SymPlGH.Evaluation.Odd.Record
