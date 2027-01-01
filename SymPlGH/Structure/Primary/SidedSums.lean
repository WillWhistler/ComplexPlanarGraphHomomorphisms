module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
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
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Sums over colourings by two shores

A colouring of a vertex set by `Fin l ⊕ Fin r` with every vertex on one shore is a colouring
by that shore. Sums weighted by the indicator of the shore are therefore sums over the
colourings by the shore (`sum_allRight`, `sum_allLeft`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open scoped BigOperators

variable {I K : Type} [Fintype I] [DecidableEq I] [CommRing K] {l r : ℕ}

omit [DecidableEq I] in
/-- A product of indicators is the indicator of the conjunction. -/
theorem prod_ite_one_zero (p : I → Prop) [DecidablePred p] :
    (∏ v, if p v then (1 : K) else 0) = if ∀ v, p v then 1 else 0 := by
  by_cases h : ∀ v, p v
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun v _ => ite_eq_left (h v)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨v, hv⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

/-- Colourings with every value a column colour. -/
def rightColourings : (I → Fin r) ≃ {c : I → Fin l ⊕ Fin r // ∀ v, (c v).isRight} where
  toFun cv := ⟨fun v => .inr (cv v), fun _ => rfl⟩
  invFun c v := (c.val v).getRight (Sum.isRight_iff.mpr (by
    have := c.property v
    rcases h : c.val v with a | b
    · rw [h] at this; cases this
    · exact ⟨b, rfl⟩))
  left_inv cv := rfl
  right_inv c := by
    apply Subtype.ext
    funext v
    have := c.property v
    rcases h : c.val v with a | b
    · rw [h] at this; cases this
    · simp [h]

/-- Colourings with every value a row colour. -/
def leftColourings : (I → Fin l) ≃ {c : I → Fin l ⊕ Fin r // ∀ v, (c v).isLeft} where
  toFun cv := ⟨fun v => .inl (cv v), fun _ => rfl⟩
  invFun c v := (c.val v).getLeft (Sum.isLeft_iff.mpr (by
    have := c.property v
    rcases h : c.val v with a | b
    · exact ⟨a, rfl⟩
    · rw [h] at this; cases this))
  left_inv cv := rfl
  right_inv c := by
    apply Subtype.ext
    funext v
    have := c.property v
    rcases h : c.val v with a | b
    · simp [h]
    · rw [h] at this; cases this

/-- Summing against the indicator that all colours are right colours is summing over right
    colourings. -/
theorem sum_allRight (g : (I → Fin l ⊕ Fin r) → K) :
    (∑ c : I → Fin l ⊕ Fin r, (∏ v, if (c v).isRight then (1 : K) else 0) * g c) =
      ∑ cv : I → Fin r, g (fun v => .inr (cv v)) := by
  simp only [prod_ite_one_zero, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter fun c => ∀ v, (c v).isRight)
    (p := fun c => ∀ v, (c v).isRight) (fun c => by simp) g]
  exact (Fintype.sum_equiv (rightColourings (l := l)) _ _ (fun _ => rfl)).symm

/-- Summing against the indicator that all colours are left colours is summing over left
    colourings. -/
theorem sum_allLeft (g : (I → Fin l ⊕ Fin r) → K) :
    (∑ c : I → Fin l ⊕ Fin r, (∏ v, if (c v).isLeft then (1 : K) else 0) * g c) =
      ∑ cv : I → Fin l, g (fun v => .inl (cv v)) := by
  simp only [prod_ite_one_zero, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter fun c => ∀ v, (c v).isLeft)
    (p := fun c => ∀ v, (c v).isLeft) (fun c => by simp) g]
  exact (Fintype.sum_equiv (leftColourings (r := r)) _ _ (fun _ => rfl)).symm

end SymPlGH.Structure.Primary
