module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Reordering the sums of the kernel test

See Section 15.

The kernel test is a sum over the letters `x_c, e_c, X_c` of the four copies of the regions, and
`Tr(M M′) = Σ_{e,f} M(e, f) M′(f, e)` is a sum over `e = (e₀, e₃)`, `f = (e₂, e₁)`, the columns
`(X₀, X₁)`, `(X₂, X₃)` and the summed letters `x₀, x₁, x₂, x₃`; `sum_reorder12` identifies the two.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Tests

open scoped BigOperators

variable {M : Type} [CommSemiring M]

/-- Two products of four sums. -/
theorem sum4_mul_sum4 {α β γ δ α' β' γ' δ' : Type} (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (A' : Finset α') (B' : Finset β') (C' : Finset γ') (D' : Finset δ')
    (f : α → β → γ → δ → M) (g : α' → β' → γ' → δ' → M) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d) * (∑ a ∈ A', ∑ b ∈ B', ∑ c ∈ C', ∑ d ∈ D', g a b c d) =
      ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ a' ∈ A', ∑ b' ∈ B', ∑ c' ∈ C', ∑ d' ∈ D',
        f a b c d * g a' b' c' d' := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => ?_
  simp only [Finset.mul_sum]

/-- **The reordering of the twelve sums of the kernel test.** -/
theorem sum_reorder12 {α ε ξ : Type} (A A' : Finset α) (R : Finset ε) (C C' : Finset ξ)
    (F : α → α → α → α → ε → ε → ε → ε → ξ → ξ → ξ → ξ → M) :
    (∑ x₀ ∈ A, ∑ x₁ ∈ A, ∑ x₂ ∈ A', ∑ x₃ ∈ A', ∑ e₀ ∈ R, ∑ e₁ ∈ R, ∑ e₂ ∈ R, ∑ e₃ ∈ R,
      ∑ X₀ ∈ C, ∑ X₁ ∈ C, ∑ X₂ ∈ C', ∑ X₃ ∈ C', F x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃) =
    ∑ e ∈ R ×ˢ R, ∑ f ∈ R ×ˢ R, ∑ X₀ ∈ C, ∑ X₁ ∈ C, ∑ x₀ ∈ A, ∑ x₁ ∈ A, ∑ X₂ ∈ C', ∑ X₃ ∈ C',
      ∑ x₂ ∈ A', ∑ x₃ ∈ A', F x₀ x₁ x₂ x₃ e.1 f.2 f.1 e.2 X₀ X₁ X₂ X₃ := by
  classical
  have h1 : (∑ t ∈ A ×ˢ (A ×ˢ (A' ×ˢ (A' ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ (C ×ˢ (C ×ˢ (C' ×ˢ C')))))))))),
      F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1
        t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2.2) =
      ∑ x₀ ∈ A, ∑ x₁ ∈ A, ∑ x₂ ∈ A', ∑ x₃ ∈ A', ∑ e₀ ∈ R, ∑ e₁ ∈ R, ∑ e₂ ∈ R, ∑ e₃ ∈ R,
        ∑ X₀ ∈ C, ∑ X₁ ∈ C, ∑ X₂ ∈ C', ∑ X₃ ∈ C', F x₀ x₁ x₂ x₃ e₀ e₁ e₂ e₃ X₀ X₁ X₂ X₃ := by
    simp only [Finset.sum_product]
  have h2 : (∑ t ∈ (R ×ˢ R) ×ˢ ((R ×ˢ R) ×ˢ (C ×ˢ (C ×ˢ (A ×ˢ (A ×ˢ (C' ×ˢ (C' ×ˢ (A' ×ˢ A')))))))),
      F t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2 t.1.1 t.2.1.2 t.2.1.1 t.1.2
        t.2.2.1 t.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.1) =
      ∑ e ∈ R ×ˢ R, ∑ f ∈ R ×ˢ R, ∑ X₀ ∈ C, ∑ X₁ ∈ C, ∑ x₀ ∈ A, ∑ x₁ ∈ A, ∑ X₂ ∈ C', ∑ X₃ ∈ C',
        ∑ x₂ ∈ A', ∑ x₃ ∈ A', F x₀ x₁ x₂ x₃ e.1 f.2 f.1 e.2 X₀ X₁ X₂ X₃ := by
    rw [Finset.sum_product, Finset.sum_congr rfl fun e _ => Finset.sum_product _ _ _]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    simp only [Finset.sum_product]
  rw [← h1, ← h2]
  refine Finset.sum_nbij'
    (fun t => ((t.2.2.2.2.1, t.2.2.2.2.2.2.2.1), (t.2.2.2.2.2.2.1, t.2.2.2.2.2.1), t.2.2.2.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.2.2.1, t.1, t.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2, t.2.2.1, t.2.2.2.1))
    (fun t => (t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2, t.1.1, t.2.1.2, t.2.1.1,
      t.1.2, t.2.2.1, t.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_product] at ht ⊢
    tauto
  · intro t ht
    simp only [Finset.mem_product] at ht ⊢
    tauto
  · intro t _; rfl
  · intro t _; rfl
  · intro t _; rfl

end Tests

end SymPlGH.Evaluation.Odd.Overlap
