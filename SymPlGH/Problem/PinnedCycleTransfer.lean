module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Matrix transfer along a pinned cycle

Fixing a state at the initial site leaves a linear path with the
same state at both ends. Reindexing the intermediate states gives
the diagonal entry of the transfer power.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Matrix BigOperators

section

variable {X K : Type*} [Fintype X] [CommSemiring K]

private def pathWeight (T : Matrix X X K) (a b : X) {n : ℕ} (p : Fin n → X) : K :=
  ∏ i : Fin (n + 1), T (Fin.cons (α := fun _ => X) a p i) (Fin.snoc (α := fun _ => X) p b i)

omit [Fintype X] in
private theorem pathWeight_succ (T : Matrix X X K) (a b : X) {n : ℕ} (p : Fin (n + 1) → X) :
    pathWeight T a b p = T a (p 0) * pathWeight T (p 0) b (Fin.tail p) := by
  have snocTail : Fin.tail (Fin.snoc (α := fun _ => X) p b) =
      Fin.snoc (α := fun _ => X) (Fin.tail p) b := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · show Fin.snoc (α := fun _ => X) p b (Fin.last n).succ =
        Fin.snoc (α := fun _ => X) (Fin.tail p) b (Fin.last n)
      rw [show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl, Fin.snoc_last, Fin.snoc_last]
    · show Fin.snoc (α := fun _ => X) p b k.castSucc.succ =
        Fin.snoc (α := fun _ => X) (Fin.tail p) b k.castSucc
      rw [show k.castSucc.succ = k.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc, Fin.snoc_castSucc]
      rfl
  unfold pathWeight
  rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.snoc_apply_zero, Fin.cons_self_tail]
  apply congrArg (T a (p 0) * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.cons_succ]
  exact congrArg (T (p i)) (congrFun snocTail i)

private theorem sum_pathWeight [DecidableEq X] (T : Matrix X X K) : ∀ (n : ℕ) (a b : X),
    (∑ p : Fin n → X, pathWeight T a b p) = (T ^ (n + 1)) a b := by
  classical
  intro n
  induction n with
  | zero =>
    intro a b
    have one (p : Fin 0 → X) : pathWeight T a b p = T a b := by
      unfold pathWeight
      rw [Fin.prod_univ_one, Fin.cons_zero]
      exact congrArg (T a) (Fin.snoc_last (α := fun _ => X) b p)
    rw [Fintype.sum_unique, pow_one]
    apply one
  | succ n ih =>
    intro a b
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).sum_comp (fun p => pathWeight T a b p),
      Fintype.sum_prod_type, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    simp only [pathWeight_succ, Fin.consEquiv_apply, Fin.cons_zero, ← Finset.mul_sum]
    change T a x * (∑ y : Fin n → X, pathWeight T x b y) = _
    rw [ih]

/-- The weight of a cyclic state sequence with its first state
fixed is a diagonal entry of the matrix power. -/
theorem pinnedCycle_product_eq_matrixPower [DecidableEq X] (T : Matrix X X K) (n : ℕ) (a : X) :
    (∑ p : Fin n → X, ∏ i : Fin (n + 1),
      T (Fin.cons (α := fun _ => X) a p i) (Fin.cons (α := fun _ => X) a p (i + 1))) = (T ^ (n + 1)) a a := by
  classical
  have step (p : Fin n → X) (i : Fin (n + 1)) :
      Fin.cons (α := fun _ => X) a p (i + 1) = Fin.snoc (α := fun _ => X) p a i := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.last_add_one, Fin.cons_zero, Fin.snoc_last]
    · have hk : k.castSucc + 1 = k.succ := by
        apply Fin.ext
        rw [Fin.val_add]
        have h : k.val + 1 < n + 1 := by omega
        simp only [Fin.val_castSucc, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n + 1 by omega),
          Nat.mod_eq_of_lt h, Fin.val_succ]
      rw [hk, Fin.cons_succ, Fin.snoc_castSucc]
  simpa only [step, pathWeight] using sum_pathWeight T n a a

/-- Pinning by an equality indicator gives the same cyclic transfer. -/
theorem pinnedCycle_indicator_eq_matrixPower [DecidableEq X] (T : Matrix X X K) (n : ℕ) (a : X) :
    (∑ p : Fin (n + 1) → X,
      if p 0 = a then ∏ i : Fin (n + 1), T (p i) (p (i + 1)) else 0) = (T ^ (n + 1)) a a := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true]
    exact pinnedCycle_product_eq_matrixPower T n a
  · intro b _ h
    simp [h]
  · simp

end

end SymPlGH.TwoSorted
