module

public import SymPlGH.Paper.HadamardPartsOneSide
public import SymPlGH.Paper.NormalForm.Basic

/-!
# Hadamard parts of two normal forms: the Hadamard factors and the multipliers

Let a block `A` have two bipartite normal forms `F` and `F'`, and suppose the combinatorial part
of the theorem on what a block determines (Section 47): the bit vectors change by a permutation
`σ` and translations `b`, `b'`, the indices by bijections `α`, `α'`, and two colours of one side
have one magnitude in `F` exactly when they have one in `F'`. Then (`exists_partData`) there are
roots of unity `γ_a`, `γ'_{a'}` with

  `H(a, a') = γ_a γ'_{a'} H̃(α a, α' a')`,

the two forms have the same vanishing degrees on each side, and the multipliers are related by
`ε̃_{α a}(d) = β_d γ_a^d ε_a(d)` with `β_d ≠ 0` off the vanishing degrees, and likewise on the
columns with `γ'`. This is equation (A.H-two) of the proof of Lemma 3.2(ii), with the constant
`ζ₀` absorbed into `γ`.
-/

@[expose] public section

namespace SymPlGH.Paper.PartsTwoForms

open SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

theorem fin2_eq_of_add_eq_zero (u v : Fin 2) : u + v = 0 ↔ u = v := by
  revert u v; decide

theorem gridFactor_ne_zero' {e : ℕ} {κ : Fin e → K} (hκ : ∀ j, κ j ≠ 0) (s u : Fin e → Fin 2) :
    gridFactor κ s u ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => by
    split_ifs
    · exact one_ne_zero
    · exact hκ j

namespace Bip

variable {L R : Type} [Fintype L] [Fintype R] {A : L → R → K} (F : BipartiteNormalForm A)

/-- The magnitude of a row. -/
def rM (x : L) : K := F.rowMagnitude (F.rowColour x).2.2
/-- The phase of a row. -/
def rP (x : L) : K := F.rowPhase (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2
/-- The magnitude of a column. -/
def cM (y : R) : K := F.colMagnitude (F.colColour y).2.2
/-- The phase of a column. -/
def cP (y : R) : K := F.colPhase (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2

theorem entry_at (x : L) (y : R) :
    A x y = F.scale * gridFactor F.coupling (F.rowColour x).1 (F.colColour y).1 *
      F.hadamard (F.rowColour x).2.1 (F.colColour y).2.1 * rM F x * cM F y * rP F x * cP F y := by
  have h := F.entry (F.rowColour x).1 (F.rowColour x).2.1 (F.rowColour x).2.2
    (F.colColour y).1 (F.colColour y).2.1 (F.colColour y).2.2
  simpa [rM, cM, rP, cP] using h

theorem rM_ne_zero (x : L) : rM F x ≠ 0 := F.rowMagnitude_reduced.1 _
theorem cM_ne_zero (y : R) : cM F y ≠ 0 := F.colMagnitude_reduced.1 _
theorem rP_ne_zero (x : L) : rP F x ≠ 0 := ne_zero_of_isOfFinOrder (F.rowPhase_root _ _ _)
theorem cP_ne_zero (y : R) : cP F y ≠ 0 := ne_zero_of_isOfFinOrder (F.colPhase_root _ _ _)
theorem hadamard_ne_zero (a b : Fin F.order) : F.hadamard a b ≠ 0 :=
  ne_zero_of_isOfFinOrder (F.hadamard_isRootHadamard.1 a b)

end Bip

open Bip

/-- **The data relating two bipartite normal forms of one block.** -/
theorem exists_partData {L R : Type} [Fintype L] [Fintype R] {A : L → R → K}
    (F F' : BipartiteNormalForm A) (σ : Fin F.bits ≃ Fin F'.bits) (b b' : Fin F'.bits → Fin 2)
    (hb : ∀ x j, (F'.rowColour x).1 (σ j) = (F.rowColour x).1 j + b (σ j))
    (hb' : ∀ y j, (F'.colColour y).1 (σ j) = (F.colColour y).1 j + b' (σ j))
    (α α' : Fin F.order ≃ Fin F'.order)
    (hα : ∀ x, (F'.rowColour x).2.1 = α (F.rowColour x).2.1)
    (hα' : ∀ y, (F'.colColour y).2.1 = α' (F.colColour y).2.1)
    (hmag : ∀ x x', rM F x = rM F x' ↔ rM F' x = rM F' x')
    (hmag' : ∀ y y', cM F y = cM F y' ↔ cM F' y = cM F' y') :
    ∃ γ γ' : Fin F.order → K, (∀ a, IsOfFinOrder (γ a)) ∧ (∀ a, IsOfFinOrder (γ' a)) ∧
      (∀ a a', F.hadamard a a' = γ a * γ' a' * F'.hadamard (α a) (α' a')) ∧
      ((∀ d, d ∈ vanishingDegrees F.rowPhase F.rowMagnitude ↔
          d ∈ vanishingDegrees F'.rowPhase F'.rowMagnitude) ∧
        ∀ d, d ∉ vanishingDegrees F.rowPhase F.rowMagnitude → ∃ β : K, β ≠ 0 ∧
          ∀ a, F'.rowProfileLaw.multiplier (α a) d = β * γ a ^ d * F.rowProfileLaw.multiplier a d) ∧
      ((∀ d, d ∈ vanishingDegrees F.colPhase F.colMagnitude ↔
          d ∈ vanishingDegrees F'.colPhase F'.colMagnitude) ∧
        ∀ d, d ∉ vanishingDegrees F.colPhase F.colMagnitude → ∃ β : K, β ≠ 0 ∧
          ∀ a, F'.colProfileLaw.multiplier (α' a) d = β * γ' a ^ d *
            F.colProfileLaw.multiplier a d) := by
  classical
  -- the ratios of the two forms on a row and on a column
  let Rr : L → K := fun x => rM F' x * rP F' x / (rM F x * rP F x)
  let Rc : R → K := fun y => cM F' y * cP F' y / (cM F y * cP F y)
  have hRr0 : ∀ x, Rr x ≠ 0 := fun x =>
    div_ne_zero (mul_ne_zero (rM_ne_zero F' x) (rP_ne_zero F' x))
      (mul_ne_zero (rM_ne_zero F x) (rP_ne_zero F x))
  have hRc0 : ∀ y, Rc y ≠ 0 := fun y =>
    div_ne_zero (mul_ne_zero (cM_ne_zero F' y) (cP_ne_zero F' y))
      (mul_ne_zero (cM_ne_zero F y) (cP_ne_zero F y))
  have hRr : ∀ x, rM F' x * rP F' x = Rr x * (rM F x * rP F x) := fun x => by
    simp only [Rr]
    rw [div_mul_cancel₀ _ (mul_ne_zero (rM_ne_zero F x) (rP_ne_zero F x))]
  have hRc : ∀ y, cM F' y * cP F' y = Rc y * (cM F y * cP F y) := fun y => by
    simp only [Rc]
    rw [div_mul_cancel₀ _ (mul_ne_zero (cM_ne_zero F y) (cP_ne_zero F y))]
  -- the grid factor of `F'` between rows and columns of one bit vector of `F`
  set g' := gridFactor F'.coupling b b' with hg'
  have hg'0 : g' ≠ 0 := gridFactor_ne_zero' F'.coupling_ne_zero b b'
  have hgrid : ∀ x y, (F.rowColour x).1 = (F.colColour y).1 →
      gridFactor F'.coupling (F'.rowColour x).1 (F'.colColour y).1 = g' := by
    intro x y hxy
    simp only [hg', gridFactor]
    refine Finset.prod_congr rfl fun j' _ => ?_
    obtain ⟨j, rfl⟩ := σ.surjective j'
    simp only [hb x j, hb' y j, hxy, add_right_inj]
  set κ := F.scale / (F'.scale * g') with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero F.scale_ne_zero (mul_ne_zero F'.scale_ne_zero hg'0)
  -- the ratios on one bit vector
  have hE : ∀ x y, (F.rowColour x).1 = (F.colColour y).1 →
      Rr x * Rc y * F'.hadamard (α (F.rowColour x).2.1) (α' (F.colColour y).2.1) =
        κ * F.hadamard (F.rowColour x).2.1 (F.colColour y).2.1 := by
    intro x y hxy
    have e1 := entry_at F x y
    have e2 := entry_at F' x y
    rw [hxy, gridFactor_self] at e1
    rw [hgrid x y hxy, hα x, hα' y] at e2
    have e := e1.symm.trans e2
    have hm : rM F x * cM F y * rP F x * cP F y ≠ 0 := by
      have := rM_ne_zero F x; have := cM_ne_zero F y; have := rP_ne_zero F x
      have := cP_ne_zero F y
      positivity
    have hs : F'.scale * g' ≠ 0 := mul_ne_zero F'.scale_ne_zero hg'0
    rw [hκ, div_mul_eq_mul_div F.scale, eq_div_iff hs]
    apply mul_right_cancel₀ hm
    have h1 := hRr x
    have h2 := hRc y
    set H' := F'.hadamard (α (F.rowColour x).2.1) (α' (F.colColour y).2.1)
    linear_combination (-1 : K) * e - F'.scale * g' * H' * (cM F' y * cP F' y) * h1 -
      F'.scale * g' * H' * (Rr x * (rM F x * rP F x)) * h2
  -- the reference colours
  set a₀ : Fin F.order := ⟨0, F.order_pos⟩
  set k₀ : Fin F.rowTwins := ⟨0, F.rowTwins_pos⟩
  set l₀ : Fin F.colTwins := ⟨0, F.colTwins_pos⟩
  let xr : (Fin F.bits → Fin 2) → Fin F.order → L := fun s a => F.rowColour.symm (s, a, k₀)
  let yc : (Fin F.bits → Fin 2) → Fin F.order → R := fun s a => F.colColour.symm (s, a, l₀)
  have hxr : ∀ s a, F.rowColour (xr s a) = (s, a, k₀) := fun s a => by simp [xr]
  have hyc : ∀ s a, F.colColour (yc s a) = (s, a, l₀) := fun s a => by simp [yc]
  let γ : Fin F.order → K := fun a => F.hadamard a a₀ / F'.hadamard (α a) (α' a₀)
  let γ' : Fin F.order → K := fun a' => Rc (yc 0 a') / Rc (yc 0 a₀)
  have hγfin : ∀ a, IsOfFinOrder (γ a) := fun a =>
    isOfFinOrder_div (F.hadamard_isRootHadamard.1 _ _) (F'.hadamard_isRootHadamard.1 _ _)
  have hγ0 : ∀ a, γ a ≠ 0 := fun a => ne_zero_of_isOfFinOrder (hγfin a)
  have hE0 : ∀ s a a', Rr (xr s a) * Rc (yc s a') * F'.hadamard (α a) (α' a') =
      κ * F.hadamard a a' := by
    intro s a a'
    have := hE (xr s a) (yc s a') (by rw [hxr, hyc])
    rwa [hxr, hyc] at this
  have hγRr : ∀ s a, Rr (xr s a) * Rc (yc s a₀) = κ * γ a := by
    intro s a
    have := hE0 s a a₀
    have h0 := hadamard_ne_zero F' (α a) (α' a₀)
    simp only [γ]
    field_simp
    linear_combination this
  have hH : ∀ a a', F.hadamard a a' = γ a * γ' a' * F'.hadamard (α a) (α' a') := by
    intro a a'
    have h1 := hE0 0 a a'
    have h2 := hγRr 0 a
    have hc := hRc0 (yc 0 a₀)
    simp only [γ']
    apply mul_left_cancel₀ hκ0
    rw [← h1]
    field_simp
    linear_combination (Rc (yc 0 a') * F'.hadamard (α a) (α' a')) * h2
  have hγ'fin : ∀ a', IsOfFinOrder (γ' a') := by
    intro a'
    have h := hH a₀ a'
    have hγa := hγ0 a₀
    have h0 := hadamard_ne_zero F' (α a₀) (α' a')
    have : γ' a' = F.hadamard a₀ a' / F'.hadamard (α a₀) (α' a') / γ a₀ := by
      rw [h]; field_simp
    rw [this]
    exact isOfFinOrder_div (isOfFinOrder_div (F.hadamard_isRootHadamard.1 _ _)
      (F'.hadamard_isRootHadamard.1 _ _)) (hγfin a₀)
  have hγ'0 : ∀ a, γ' a ≠ 0 := fun a => ne_zero_of_isOfFinOrder (hγ'fin a)
  refine ⟨γ, γ', hγfin, hγ'fin, hH, ?_, ?_⟩
  · -- the rows
    set su : Fin F.bits → Fin 2 := fun j => b (σ j)
    refine side_relation F.rowColour F'.rowColour F.order_pos F.rowMagnitude F'.rowMagnitude
      F.rowMagnitude_reduced.1 F'.rowMagnitude_reduced.1 F.rowPhase F'.rowPhase F.rowProfileLaw
      F'.rowProfileLaw F.rowSignLaw α su (fun x a => ?_) hmag γ hγ0 (κ / Rc (yc su a₀))
      (div_ne_zero hκ0 (hRc0 _)) (fun x hx => ?_)
    · rw [hα x, α.apply_eq_iff_eq]
      refine and_congr_left fun _ => ⟨fun h => funext fun j => ?_, fun h => funext fun j' => ?_⟩
      · have := hb x j
        rw [h] at this
        exact ((fin2_eq_of_add_eq_zero _ _).1 this.symm)
      · obtain ⟨j, rfl⟩ := σ.surjective j'
        rw [hb x j, h]
        exact (fin2_eq_of_add_eq_zero _ _).2 rfl
    · have h1 := hRr x
      have hcol : (F.rowColour x).1 = (F.colColour (yc su a₀)).1 := by rw [hyc, hx]
      have h2 := hE x (yc su a₀) hcol
      rw [hyc] at h2
      have h3 : Rr x * Rc (yc su a₀) = κ * γ (F.rowColour x).2.1 := by
        have h0 := hadamard_ne_zero F' (α (F.rowColour x).2.1) (α' a₀)
        simp only [γ]
        field_simp
        linear_combination h2
      change rM F' x * rP F' x = κ / Rc (yc su a₀) * γ (F.rowColour x).2.1 * (rM F x * rP F x)
      rw [h1]
      have hc := hRc0 (yc su a₀)
      field_simp
      linear_combination (rM F x * rP F x) * h3
  · -- the columns
    set su' : Fin F.bits → Fin 2 := fun j => b' (σ j)
    refine side_relation F.colColour F'.colColour F.order_pos F.colMagnitude F'.colMagnitude
      F.colMagnitude_reduced.1 F'.colMagnitude_reduced.1 F.colPhase F'.colPhase F.colProfileLaw
      F'.colProfileLaw F.colSignLaw α' su' (fun y a => ?_) hmag' γ' hγ'0
      (κ * γ a₀ / Rr (xr su' a₀)) (div_ne_zero (mul_ne_zero hκ0 (hγ0 a₀)) (hRr0 _))
      (fun y hy => ?_)
    · rw [hα' y, α'.apply_eq_iff_eq]
      refine and_congr_left fun _ => ⟨fun h => funext fun j => ?_, fun h => funext fun j' => ?_⟩
      · have := hb' y j
        rw [h] at this
        exact ((fin2_eq_of_add_eq_zero _ _).1 this.symm)
      · obtain ⟨j, rfl⟩ := σ.surjective j'
        rw [hb' y j, h]
        exact (fin2_eq_of_add_eq_zero _ _).2 rfl
    · have h1 := hRc y
      have hrow : (F.rowColour (xr su' a₀)).1 = (F.colColour y).1 := by rw [hxr, hy]
      have h2 := hE (xr su' a₀) y hrow
      rw [hxr] at h2
      have h3 : Rr (xr su' a₀) * Rc y = κ * (γ a₀ * γ' (F.colColour y).2.1) := by
        have h0 := hadamard_ne_zero F' (α a₀) (α' (F.colColour y).2.1)
        have hh := hH a₀ (F.colColour y).2.1
        rw [hh] at h2
        apply mul_right_cancel₀ h0
        linear_combination h2
      change cM F' y * cP F' y =
        κ * γ a₀ / Rr (xr su' a₀) * γ' (F.colColour y).2.1 * (cM F y * cP F y)
      rw [h1]
      have hc := hRr0 (xr su' a₀)
      field_simp
      linear_combination (cM F y * cP F y) * h3

end SymPlGH.Paper.PartsTwoForms
