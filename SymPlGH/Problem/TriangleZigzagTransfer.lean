module

public import SymPlGH.Problem.TriangleZigzagResidue
public import SymPlGH.Problem.PinnedCycleTransfer

/-!
# Transfer through the three column phases

A cyclic row assignment has two state coordinates and one internal
colour per block. Summing the internal colour yields the transfer
entry between consecutive states.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TriangleZigzag

open scoped BigOperators Matrix

/-- The blocks of the zigzag, each of three sites. -/
abbrev Block (j : ℕ) := Fin (2 * j + 2)

private def site (j : ℕ) : Block j × Fin 3 ≃ Site j :=
  finProdFinEquiv.trans (finCongr (by omega))

private theorem site_val {j : ℕ} (b : Block j) (s : Fin 3) :
    (site j (b, s)).val = s.val + 3 * b.val := rfl

private theorem site_phase {j : ℕ} (b : Block j) (s : Fin 3) : phase (site j (b, s)) = s := by
  apply Fin.ext
  change (site j (b, s)).val % 3 = _
  rw [site_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]

private theorem site_succ_zero {j : ℕ} (b : Block j) : site j (b, 0) + 1 = site j (b, 1) := by
  apply Fin.ext
  rw [Fin.val_add, site_val, site_val, Fin.val_one']
  have h := b.isLt
  change (0 + 3 * b.val + 1 % (6 * j + 6)) % (6 * j + 6) = 1 + 3 * b.val
  rw [Nat.mod_eq_of_lt (show 1 < 6 * j + 6 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem site_succ_one {j : ℕ} (b : Block j) : site j (b, 1) + 1 = site j (b, 2) := by
  apply Fin.ext
  rw [Fin.val_add, site_val, site_val, Fin.val_one']
  have h := b.isLt
  change (1 + 3 * b.val + 1 % (6 * j + 6)) % (6 * j + 6) = 2 + 3 * b.val
  rw [Nat.mod_eq_of_lt (show 1 < 6 * j + 6 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem site_succ_two {j : ℕ} (b : Block j) : site j (b, 2) + 1 = site j (b + 1, 0) := by
  apply Fin.ext
  rw [Fin.val_add, site_val, site_val, Fin.val_add, Fin.val_one', Fin.val_one',
    Nat.mod_eq_of_lt (show 1 < 6 * j + 6 by omega), Nat.mod_eq_of_lt (show 1 < 2 * j + 2 by omega)]
  change (2 + 3 * b.val + 1) % (6 * j + 6) = 0 + 3 * ((b.val + 1) % (2 * j + 2))
  have h := b.isLt
  by_cases last : b.val + 1 = 2 * j + 2
  · rw [show 2 + 3 * b.val + 1 = 6 * j + 6 by omega, last, Nat.mod_self, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (show b.val + 1 < 2 * j + 2 by omega),
      Nat.mod_eq_of_lt (show 2 + 3 * b.val + 1 < 6 * j + 6 by omega)]
    omega

private theorem site_root_zero (j : ℕ) : site j (0, 0) = 0 := Fin.ext rfl
private theorem site_root_one (j : ℕ) : site j (0, 1) = 1 := Fin.ext rfl

private def blockColumns (j : ℕ) : Block j × Fin 3 ≃ Site j :=
  (site j).trans (Equiv.addRight 1)

section

variable {A K : Type*} [CommSemiring K]

def TriangleZigzagTransfer.blockWeight (tables : Fin 3 → A → A → A → K) (a : A × A) (y : A) (b : A × A) : K :=
  tables 1 a.1 a.2 y * tables 2 a.2 y b.1 * tables 0 y b.1 b.2
open TriangleZigzagTransfer

/-- Rows index source states and columns index destination states.
The private middle row is summed out in each step. -/
def transfer [Fintype A] (tables : Fin 3 → A → A → A → K) : Matrix (A × A) (A × A) K :=
  fun a b => ∑ y : A, blockWeight tables a y b

private theorem group_columns (j : ℕ) (tables : Fin 3 → A → A → A → K) (x : Site j → A) :
    (∏ i : Site j, tables (phase i) (x (i - 1)) (x i) (x (i + 1))) =
      ∏ b : Block j, blockWeight tables (x (site j (b, 0)), x (site j (b, 1))) (x (site j (b, 2)))
        (x (site j (b + 1, 0)), x (site j (b + 1, 1))) := by
  rw [← (blockColumns j).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  rw [Fin.prod_univ_three]
  change tables (phase (site j (b, 0) + 1)) (x (site j (b, 0) + 1 - 1)) (x (site j (b, 0) + 1))
      (x (site j (b, 0) + 1 + 1)) *
    tables (phase (site j (b, 1) + 1)) (x (site j (b, 1) + 1 - 1)) (x (site j (b, 1) + 1))
      (x (site j (b, 1) + 1 + 1)) *
    tables (phase (site j (b, 2) + 1)) (x (site j (b, 2) + 1 - 1)) (x (site j (b, 2) + 1))
      (x (site j (b, 2) + 1 + 1)) = _
  have predOne : site j (b, 1) - 1 = site j (b, 0) :=
    sub_eq_iff_eq_add.mpr (site_succ_zero b).symm
  have predTwo : site j (b, 2) - 1 = site j (b, 1) :=
    sub_eq_iff_eq_add.mpr (site_succ_one b).symm
  have predZero : site j (b + 1, 0) - 1 = site j (b, 2) :=
    sub_eq_iff_eq_add.mpr (site_succ_two b).symm
  simp only [site_succ_zero, site_succ_one, site_succ_two, site_phase, predOne, predTwo, predZero,
    blockWeight]

private def tripleEquiv (A : Type*) : ((A × A) × A) ≃ (Fin 3 → A) where
  toFun q := ![q.1.1, q.1.2, q.2]
  invFun q := ((q 0, q 1), q 2)
  left_inv := by intro q; rfl
  right_inv := by intro q; funext i; fin_cases i <;> rfl

private def rowsEquiv (j : ℕ) (A : Type*) :
    ((Block j → A × A) × (Block j → A)) ≃ (Site j → A) :=
  (Equiv.arrowProdEquivProdArrow (Block j) (fun _ => A × A) (fun _ => A)).symm.trans
    (((Equiv.refl (Block j)).arrowCongr (tripleEquiv A)).trans
      ((Equiv.curry (Block j) (Fin 3) A).symm.trans ((site j).arrowCongr (Equiv.refl A))))

private theorem rowsEquiv_apply_site (j : ℕ) (q : (Block j → A × A) × (Block j → A))
    (b : Block j) (s : Fin 3) :
    rowsEquiv j A q (site j (b, s)) = tripleEquiv A (q.1 b, q.2 b) s := by
  change tripleEquiv A (q.1 (((site j).symm (site j (b, s))).1),
    q.2 (((site j).symm (site j (b, s))).1)) (((site j).symm (site j (b, s))).2) = _
  rw [Equiv.symm_apply_apply]

/-- The cyclic product of the three local tables, summed over row
assignments with its first two rows fixed, equals a transfer power. -/
theorem pinned_product_eq_matrixPower [Fintype A] [DecidableEq A] (j : ℕ)
    (tables : Fin 3 → A → A → A → K) (a : A × A) :
    (∑ x : Site j → A, if (x 0, x 1) = a then
      ∏ i : Site j, tables (phase i) (x (i - 1)) (x i) (x (i + 1)) else 0) =
      (transfer tables ^ (2 * j + 2)) a a := by
  classical
  let f (s : Block j → A × A) (y : Block j → A) : K :=
    ∏ b : Block j, blockWeight tables (s b) (y b) (s (b + 1))
  rw [← (rowsEquiv j A).sum_comp, Fintype.sum_prod_type]
  calc
    _ = ∑ s : Block j → A × A, if s 0 = a then ∑ y : Block j → A, f s y else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      have pins (y : Block j → A) : ((rowsEquiv j A (s, y)) 0, (rowsEquiv j A (s, y)) 1) = s 0 := by
        rw [← site_root_zero j, ← site_root_one j]
        simp only [rowsEquiv_apply_site]
        rfl
      simp only [pins]
      by_cases h : s 0 = a
      · simp only [h, ite_true]
        apply Finset.sum_congr rfl
        intro y _
        rw [group_columns]
        simp only [f, rowsEquiv_apply_site]
        rfl
      · simp [h]
    _ = ∑ s : Block j → A × A, if s 0 = a then
          ∏ b : Block j, transfer tables (s b) (s (b + 1)) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [show (∑ y : Block j → A, f s y) = ∏ b, transfer tables (s b) (s (b + 1)) from
        (Fintype.prod_sum (fun b y => blockWeight tables (s b) y (s (b + 1)))).symm]
    _ = _ := pinnedCycle_indicator_eq_matrixPower (transfer tables) (2 * j + 1) a

end

end SymPlGH.TwoSorted.TriangleZigzag
