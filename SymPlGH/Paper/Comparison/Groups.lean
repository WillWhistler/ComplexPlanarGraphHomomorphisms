module

public import SymPlGH.Paper.Comparison.Models

/-!
# The six groups of order at most eight in which `4a = 0`

The models `ℤ/1`, `ℤ/2`, `ℤ/4`, `(ℤ/2)²`, `ℤ/2 × ℤ/4` and `(ℤ/2)³`, with their generators, and
their numbers of nondegenerate symmetric bicharacters: `1`, `1`, `2`, `4`, `4` and `28`, together
`40`.
-/

@[expose] public section

namespace SymPlGH.Paper.Comparison

/-- The additive group of `ℤ/2` of its ring structure. -/
local instance (priority := high) zmodTwoAddCommGroup : AddCommGroup (ZMod 2) :=
  (ZMod.commRing 2).toAddCommGroup

/-- The trivial group. -/
def model₁ : Model where
  G := Unit
  r := 0
  gen := Fin.elim0
  coef _ := Fin.elim0
  ord := Fin.elim0
  P := 0
  idx := Fin.elim0
  pr := Fin.elim0
  N := 1
  enum := finOneEquiv

/-- The group `ℤ/2`. -/
def model₂ : Model where
  G := ZMod 2
  r := 1
  gen _ := 1
  coef g _ := g.val
  ord _ := 2
  P := 1
  idx _ _ := 0
  pr _ := (0, 0)
  N := 2
  enum := Equiv.refl _

/-- The group `ℤ/4`. -/
def model₄ : Model where
  G := ZMod 4
  r := 1
  gen _ := 1
  coef g _ := g.val
  ord _ := 4
  P := 1
  idx _ _ := 0
  pr _ := (0, 0)
  N := 4
  enum := Equiv.refl _

/-- The group `(ℤ/2)²`. -/
def model₂₂ : Model where
  G := ZMod 2 × ZMod 2
  r := 2
  gen := ![(1, 0), (0, 1)]
  coef g := ![g.1.val, g.2.val]
  ord := ![2, 2]
  P := 3
  idx := ![![0, 1], ![1, 2]]
  pr := ![(0, 0), (0, 1), (1, 1)]
  N := 2 * 2
  enum := finProdFinEquiv.symm

/-- The group `ℤ/2 × ℤ/4`. -/
def model₂₄ : Model where
  G := ZMod 2 × ZMod 4
  r := 2
  gen := ![(1, 0), (0, 1)]
  coef g := ![g.1.val, g.2.val]
  ord := ![2, 4]
  P := 3
  idx := ![![0, 1], ![1, 2]]
  pr := ![(0, 0), (0, 1), (1, 1)]
  N := 2 * 4
  enum := finProdFinEquiv.symm

/-- The group `(ℤ/2)³`. -/
def model₂₂₂ : Model where
  G := ZMod 2 × ZMod 2 × ZMod 2
  r := 3
  gen := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  coef g := ![g.1.val, g.2.1.val, g.2.2.val]
  ord := ![2, 2, 2]
  P := 6
  idx := ![![0, 1, 2], ![1, 3, 4], ![2, 4, 5]]
  pr := ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
  N := 2 * (2 * 2)
  enum := finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

theorem model₁_valid : model₁.Valid where
  span := by decide
  coef_gen := by decide
  four := by decide
  coef_add := by decide
  ord_gen := by decide
  idx_symm := by decide
  idx_pr := by decide
  pr_idx := by decide

theorem model₂_valid : model₂.Valid where
  span := by decide
  coef_gen := by decide
  four := by decide
  coef_add := by decide
  ord_gen := by decide
  idx_symm := by decide
  idx_pr := by decide
  pr_idx := by decide

theorem model₄_valid : model₄.Valid where
  span := by decide
  coef_gen := by decide
  four := by decide
  coef_add := by decide
  ord_gen := by decide
  idx_symm := by decide
  idx_pr := by decide
  pr_idx := by decide

theorem model₂₂_valid : model₂₂.Valid where
  span := by decide
  coef_gen := by decide
  four := by decide
  coef_add := by decide
  ord_gen := by decide
  idx_symm := by decide
  idx_pr := by decide
  pr_idx := by decide

theorem model₂₄_valid : model₂₄.Valid where
  span := by decide
  coef_gen := by decide
  four := by decide
  coef_add := by decide
  ord_gen := by decide
  idx_symm := by decide
  idx_pr := by decide
  pr_idx := by decide

theorem model₂₂₂_valid : model₂₂₂.Valid where
  span := by decide
  coef_gen := by decide
  four := by decide
  coef_add := by decide
  ord_gen := by decide
  idx_symm := by decide
  idx_pr := by decide
  pr_idx := by decide

/-! ### The numbers of good parameters -/

/-- When every generator has order two, the good parameters take the values `0` and `2`, and
they are counted through their halves. -/
theorem card_good_of_ord_two {X : Model} (h2 : ∀ t, X.ord (X.pr t).1 = 2) :
    (Finset.univ.filter (Good X)).card =
      (Finset.univ.filter fun q : Fin X.P → Bool => Good X fun t => if q t then 2 else 0).card := by
  have hv : ∀ v : ZMod 4, ((2 : ℕ) : ZMod 4) * v = 0 → v = 0 ∨ v = 2 := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have hval : ∀ p, Good X p → ∀ t, p t = 0 ∨ p t = 2 := fun p hp t =>
    hv _ (by simpa [h2 t] using (hp.1 t).1)
  refine Finset.card_bij' (fun p _ t => decide (p t = 2)) (fun q _ t => if q t then 2 else 0)
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    convert hp using 2 with t
    rcases hval p hp t with h | h <;> simp [h, h02]
  · intro q hq
    simpa using hq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    funext t
    rcases hval p hp t with h | h <;> simp [h, h02]
  · intro q _
    funext t
    cases h : q t <;> simp [h, h02]

theorem card_good_model₁ : (Finset.univ.filter (Good model₁)).card = 1 := by decide +kernel
theorem card_good_model₂ : (Finset.univ.filter (Good model₂)).card = 1 := by decide +kernel
theorem card_good_model₄ : (Finset.univ.filter (Good model₄)).card = 2 := by decide +kernel
theorem card_good_model₂₂ : (Finset.univ.filter (Good model₂₂)).card = 4 := by decide +kernel
theorem card_good_model₂₄ : (Finset.univ.filter (Good model₂₄)).card = 4 := by decide +kernel
theorem card_good_model₂₂₂ : (Finset.univ.filter (Good model₂₂₂)).card = 28 := by
  rw [card_good_of_ord_two (by decide)]
  decide +kernel

end SymPlGH.Paper.Comparison
