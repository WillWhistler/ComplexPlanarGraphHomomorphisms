module

public import SymPlGH.Algebra.SuperStar.StarMatrixUnits
public import SymPlGH.Algebra.Super.Sign

/-!
# One parity pattern for the matrix units of all blocks

Section 17 (on an M block its implementing unitary intertwines the two grading involutions up to sign, so it
preserves the unordered pair of their multiplicities; homogeneous matrix units, with `p = p_i`, `q = p_j` for `E_ij`).

Let `c` be matrix units of the blocks of a finite `*`-superalgebra, each block `l` with homogeneous units of the degrees
`π_l(p) + π_l(q)` for a parity pattern `π_l` of its indices. Permuting the indices inside a block keeps matrix units
(`StarMatrixUnits.reindex`), and complementing a pattern keeps the degrees (`sgn_add_one_mul`). Two patterns with the
same number of odd indices differ by a permutation (`exists_perm_pattern`), so when each block has the unordered pair of
multiplicities `{t, B - t}` of one pattern `π`, the units of all blocks can be reindexed to the single pattern `π`
(`StarMatrixUnits.exists_onePattern`), keeping the diagonal sums of the blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Algebra.Super
open scoped BigOperators

variable {A : FinSuperStarAlgebra}

/-- **Permuting the indices inside each block keeps matrix units.** -/
theorem StarMatrixUnits.reindex {r s : ℕ} {c : Fin r → Fin s → Fin s → Fin A.N → ℂ} (hc : StarMatrixUnits A c)
    (σ : Fin r → Equiv.Perm (Fin s)) : StarMatrixUnits A (fun l p q => c l (σ l p) (σ l q)) where
  mul l p q l' p' q' := by
    rw [hc.mul]
    by_cases hl : l = l'
    · subst hl
      by_cases hq : q = p'
      · rw [ite_eq_left ⟨rfl, congrArg (σ l) hq⟩, ite_eq_left ⟨rfl, hq⟩]
      · rw [ite_eq_right fun h => hq ((σ l).injective h.2), ite_eq_right fun h => hq h.2]
    · rw [ite_eq_right fun h => hl h.1, ite_eq_right fun h => hl h.1]
  star l p q := hc.star l (σ l p) (σ l q)
  sum := by
    rw [← hc.sum]
    exact Finset.sum_congr rfl fun l _ => Equiv.sum_comp (σ l) fun p => c l p p

/-- The number of even positions of a parity pattern is `B` minus the number of odd positions. -/
theorem card_pattern_zero {B : ℕ} (f : Fin B → ZMod 2) :
    (Finset.univ.filter fun p => f p = 0).card = B - (Finset.univ.filter fun p => f p = 1).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin B))) (fun p => f p = 1)
  have he : (Finset.univ.filter fun p => ¬ f p = 1) = Finset.univ.filter fun p => f p = 0 := by
    refine Finset.filter_congr fun p _ => ?_
    rcases zmod2_cases (f p) with h0 | h1
    · rw [h0]
      decide
    · rw [h1]
      decide
  rw [he, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- **Two patterns with the same number of odd indices differ by a permutation.** -/
theorem exists_perm_pattern {B : ℕ} (f g : Fin B → ZMod 2)
    (h : (Finset.univ.filter fun p => f p = 1).card = (Finset.univ.filter fun p => g p = 1).card) :
    ∃ σ : Equiv.Perm (Fin B), ∀ p, f (σ p) = g p := by
  have hc : ∀ e : ZMod 2, Fintype.card { a // g a = e } = Fintype.card { a // f a = e } := fun e => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    rcases zmod2_cases e with h0 | h1
    · rw [h0, card_pattern_zero, card_pattern_zero, h]
    · rw [h1, h]
  exact ⟨Equiv.ofFiberEquiv fun e => Fintype.equivOfCardEq (hc e), fun p => Equiv.ofFiberEquiv_map _ p⟩

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
