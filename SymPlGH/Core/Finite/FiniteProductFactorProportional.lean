module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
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
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Compare the factors of two finite products

One nonzero common entry suffices. Varying one input at a time
identifies the factor at that input up to its own nonzero scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Core

open scoped BigOperators Classical

variable {I K : Type*} [Fintype I] [Field K] {X : I → Type*}

private theorem scaledProduct_update_balance (f : ∀ j, X j → K)
    (c : K) (anchor : ∀ j, X j) (i : I) (x : X i) :
    (c * ∏ j, f j (Function.update anchor i x j)) * f i (anchor i) =
      (c * ∏ j, f j (anchor j)) * f i x := by
  have changed :
      (fun j => f j (Function.update anchor i x j)) =
        Function.update (fun j => f j (anchor j)) i (f i x) := by
    funext j
    by_cases same : j = i
    · subst j
      simp
    · simp [Function.update_of_ne same]
  rw [changed, Finset.prod_update_of_mem (Finset.mem_univ i)]
  conv_rhs =>
    rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (anchor j)) (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  ac_rfl

/-- Each coordinate factor is proportional to its partner in an
equal product table with a nonzero entry. -/
theorem exists_proportional_of_scaledProduct_eq
    (f g : ∀ j, X j → K) (c e : K) (anchor : ∀ j, X j)
    (read : ∀ a : ∀ j, X j, c * (∏ j, f j (a j)) = e * (∏ j, g j (a j)))
    (live : c * (∏ j, f j (anchor j)) ≠ 0) :
    ∀ i, ∃ ratio : Kˣ, ∀ x, f i x = (ratio : K) * g i x := by
  let T := c * ∏ j, f j (anchor j)
  have fLive (i : I) : f i (anchor i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul live) i (Finset.mem_univ i)
  have gLive (i : I) : g i (anchor i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (read anchor ▸ live)) i (Finset.mem_univ i)
  intro i
  let ratio := Units.mk0 (f i (anchor i) / g i (anchor i)) (div_ne_zero (fLive i) (gLive i))
  refine ⟨ratio,fun x => ?_⟩
  let A := c * ∏ j, f j (Function.update anchor i x j)
  have left : A * f i (anchor i) = T * f i x :=
    scaledProduct_update_balance f c anchor i x
  have right : A * g i (anchor i) = T * g i x := by
    change (c * ∏ j, f j (Function.update anchor i x j)) * _ =
      (c * ∏ j, f j (anchor j)) * _
    rw [read, read]
    exact scaledProduct_update_balance g e anchor i x
  have equal : f i x * g i (anchor i) = f i (anchor i) * g i x := by
    apply mul_left_cancel₀ live
    change T * (f i x * g i (anchor i)) = T * (f i (anchor i) * g i x)
    rw [← mul_assoc, ← left, mul_left_comm T, ← right]
    ac_rfl
  change f i x = f i (anchor i) / g i (anchor i) * g i x
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff (gLive i)).mpr equal

end SymPlGH.Core
