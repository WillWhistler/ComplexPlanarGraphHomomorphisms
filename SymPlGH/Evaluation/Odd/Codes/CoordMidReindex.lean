module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Basic.Complex.Basic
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
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-!
# The product carried by an action of coordinates, along a reindexing of the coordinates (Lemma 15.17)

See Lemma 15.17.

The premise "the action carries the product (2)" of `coordMidSlice_mul_of_act` is invariant under a bijection `e` of
the coordinates (`coordMidAct_of_reindex`): it holds for the isometry `i`, the action `A` and the passage `q` when it
holds for them read through `e⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {X X' H Y : Type} [Fintype X] [Fintype X'] [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **The product carried by an action of coordinates, along a reindexing** (Lemma 15.17). -/
theorem coordMidAct_of_reindex (e : X ≃ X') (i : Matrix X H ℂ) (A : X → Matrix Y Y ℂ) (q : Matrix (X × H) (H × X) ℂ)
    (m : Matrix H (H × H) ℂ) (y₁ y₂ : H)
    (h : ∑ y, ∑ v, ∑ w, ∑ w₁, (i (e.symm v) y * i (e.symm w) y₂ * q (e.symm w₁, y) (y₁, e.symm w)) •
        (A (e.symm v) * A (e.symm w₁)) =
      ∑ w', (∑ g, m g (y₁, y₂) * i (e.symm w') g) • A (e.symm w')) :
    ∑ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ w', (∑ g, m g (y₁, y₂) * i w' g) • A w' := by
  have hL : ∀ y, ∑ v, ∑ w, ∑ w₁, (i v y * i w y₂ * q (w₁, y) (y₁, w)) • (A v * A w₁) =
      ∑ v, ∑ w, ∑ w₁, (i (e.symm v) y * i (e.symm w) y₂ * q (e.symm w₁, y) (y₁, e.symm w)) •
        (A (e.symm v) * A (e.symm w₁)) := fun y => by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Equiv.sum_comp e.symm]
  rw [Finset.sum_congr rfl fun y _ => hL y, h, ← Equiv.sum_comp e.symm]

end SymPlGH.Evaluation.Odd.Codes
