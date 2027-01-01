module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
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
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.TypeStar

/-!
# The split of a matrix with two complementary row-ratio relations

Lemma 33.6, the computation. Colours are pairs `(p, x)`.
Suppose a symmetric matrix `A` with nonzero entries and unit diagonal has

* (R1) for columns with the same `x`, the ratio of the two columns is the same
  on rows with the same `p`;
* (R2) for columns with the same `p`, the ratio of the two columns is the same
  on rows with the same `x`.

Then, with a base point `o = (p₀, x₀)`,

  `A((p,x),(p',x')) = g(p,x) g(p',x') U(p,p') V(x,x')`,

`U(p,p') = A((p,x₀),(p',x₀))`, `V(x,x') = A((p₀,x),(p₀,x'))` and
`g(p,x) = A((p,x),o) / (A((p,x₀),o) A((p₀,x),o))` (`split_formula`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

variable {α β : Type*}

/-- The gauge `g(p,x) = A((p,x),o) / (A((p,x₀),o) A((p₀,x),o))`. -/
def splitGauge (A : α × β → α × β → ℂ) (p₀ : α) (x₀ : β) (u : α × β) : ℂ :=
  A u (p₀, x₀) / (A (u.1, x₀) (p₀, x₀) * A (p₀, u.2) (p₀, x₀))

/-- **The split** (Lemma 33.6). -/
theorem split_formula (A : α × β → α × β → ℂ) (ne : ∀ u v, A u v ≠ 0)
    (sym : ∀ u v, A u v = A v u) (one : ∀ u, A u u = 1)
    (R1 : ∀ (x : β) (p p' : α) (a b : α × β), a.1 = b.1 →
      A a (p', x) / A a (p, x) = A b (p', x) / A b (p, x))
    (R2 : ∀ (p : α) (x x' : β) (a b : α × β), a.2 = b.2 →
      A a (p, x') / A a (p, x) = A b (p, x') / A b (p, x))
    (p₀ : α) (x₀ : β) (p p' : α) (x x' : β) :
    A (p, x) (p', x') = splitGauge A p₀ x₀ (p, x) * splitGauge A p₀ x₀ (p', x') *
      A (p, x₀) (p', x₀) * A (p₀, x) (p₀, x') := by
  have solve : ∀ {X Y Z W : ℂ}, Y ≠ 0 → W ≠ 0 → X / Y = Z / W → X = Z * Y / W := by
    intro X Y Z W hY hW h
    rw [div_eq_div_iff hY hW] at h
    rw [eq_div_iff hW, h]
  have T1 := solve (ne _ _) (ne _ _) (R2 p' x₀ x' (p, x) (p₀, x) rfl)
  have T3 := solve (ne _ _) (ne _ _) (R1 x₀ p₀ p' (p, x) (p, x₀) rfl)
  have T4 := solve (ne _ _) (ne _ _) (R1 x' p₀ p' (p₀, x) (p₀, x₀) rfl)
  have T5 := solve (ne _ _) (ne _ _) (R1 x₀ p₀ p' (p₀, x) (p₀, x₀) rfl)
  rw [one] at T5
  rw [T1, T3, T4, T5]
  simp only [splitGauge]
  rw [sym (p₀, x₀) (p', x'), sym (p₀, x₀) (p', x₀), sym (p₀, x₀) (p₀, x')]
  have n1 := ne (p, x₀) (p₀, x₀)
  have n2 := ne (p₀, x) (p₀, x₀)
  have n3 := ne (p', x₀) (p₀, x₀)
  have n4 := ne (p₀, x') (p₀, x₀)
  field_simp

/-- At unit diagonal the gauge squares to one. -/
theorem splitGauge_sq (A : α × β → α × β → ℂ) (ne : ∀ u v, A u v ≠ 0)
    (sym : ∀ u v, A u v = A v u) (one : ∀ u, A u u = 1)
    (R1 : ∀ (x : β) (p p' : α) (a b : α × β), a.1 = b.1 →
      A a (p', x) / A a (p, x) = A b (p', x) / A b (p, x))
    (R2 : ∀ (p : α) (x x' : β) (a b : α × β), a.2 = b.2 →
      A a (p, x') / A a (p, x) = A b (p, x') / A b (p, x))
    (p₀ : α) (x₀ : β) (u : α × β) : splitGauge A p₀ x₀ u * splitGauge A p₀ x₀ u = 1 := by
  obtain ⟨p, x⟩ := u
  have h := split_formula A ne sym one R1 R2 p₀ x₀ p p x x
  simp only [one, mul_one] at h
  linear_combination -h

end SymPlGH.Hardness.Ordinary.Channel
