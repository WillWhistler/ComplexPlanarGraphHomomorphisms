module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTwists
public import SymPlGH.Evaluation.Odd.Record.InsertStepFacts
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep
/-!
# Facts for a cap of a cap system

Lemma 13.27 and Theorem 15.20.

* `capVerticesTw_props`: the positions of each cap are increasing, one for each input letter of its
  coupon, with one twist each.
* `invSum_swap`: moving a disjoint group of positions from the front of an order to its end changes
  the Koszul exponent by the product of the two parities.
* `blkProd_cons`: a block moved from the front of a block product to its end, with that sign.
* `spinParity_slice`: the parity of the indices of a block is the sum of the profile at its positions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Odd.Overlap (sgn)
open scoped BigOperators

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **Moving a group of positions from the front to the end** of an order: the Koszul exponent
changes by the product of the parities of the two groups, the positions being distinct. -/
theorem invSum_swap (par : ℕ → ZMod 2) (A B : List ℕ) (hd : ∀ a ∈ A, ∀ b ∈ B, a ≠ b) :
    invSum par (A ++ B) = invSum par (B ++ A) + (A.map par).sum * (B.map par).sum := by
  rw [invSum_append_cross, invSum_append_cross]
  have h2 : (B.map fun x => (A.map fun y => if y < x then par x * par y else 0).sum).sum =
      (A.map fun y => (B.map fun x => if y < x then par x * par y else 0).sum).sum := by
    clear hd
    induction B with
    | nil => simp
    | cons b B ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, ← List.sum_map_add]
  have key : (A.map fun x => (B.map fun y => if y < x then par x * par y else 0).sum).sum +
      (B.map fun x => (A.map fun y => if y < x then par x * par y else 0).sum).sum =
      (A.map par).sum * (B.map par).sum := by
    rw [h2, ← List.sum_map_add, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [← List.sum_map_add, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    have hne := hd x hx y hy
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · simp [h, show ¬ y < x by omega, mul_comm]
    · simp [h, show ¬ x < y by omega]
  have hz : ∀ z : ZMod 2, z + z = 0 := by decide
  calc invSum par A + invSum par B + (A.map fun x => (B.map fun y => if y < x then par x * par y else 0).sum).sum
      = invSum par B + invSum par A + (B.map fun x => (A.map fun y => if y < x then par x * par y else 0).sum).sum +
          ((A.map fun x => (B.map fun y => if y < x then par x * par y else 0).sum).sum +
           (B.map fun x => (A.map fun y => if y < x then par x * par y else 0).sum).sum) := by
        have := hz ((B.map fun x => (A.map fun y => if y < x then par x * par y else 0).sum).sum)
        linear_combination (-1 : ZMod 2) * this
    _ = _ := by rw [key]

end SymPlGH.Evaluation.Odd.Record
