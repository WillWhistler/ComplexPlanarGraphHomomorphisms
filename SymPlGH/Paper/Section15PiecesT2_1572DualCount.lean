module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Complex.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lemma 15.75 (T2b): balanced edges carry equal dimensions

The counting behind the bijectivity of the transport (Lemma 15.75 (T2b)): the atoms of `𝒞` are joined by the pieces,
an edge `i → j` for a label `x` when `iG_x = G_x j ≠ 0`. Each label gives at most one edge out of and into every
atom, and every atom has as many edges in as out (the two closures of the pieces, summed over the labels). The
transport along an edge is injective, so the dimensions of the calculus grow along the edges; summed over all
edges the growth is zero, so every transport is a bijection.

* `eq_weights_of_balanced`: a weight that does not decrease along the edges of a balanced graph is constant along them.
* `bijective_of_balanced`: injective linear maps along the edges of a balanced graph are bijective.

Paper: Lemma 15.75 (T2b); Lemma 15.72 (the counting of the cuts, from the two closures of Step 6).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open scoped BigOperators

section Balanced

variable {A X : Type} [Fintype A] [Fintype X] (E : X → A → A → Prop)

/-- The edges of a label graph ending at an atom are counted by their labels. -/
theorem card_edges_into [DecidableEq A] [∀ x i j, Decidable (E x i j)]
    (hg : ∀ x i i' j, E x i j → E x i' j → i = i') (a : A) :
    ((Finset.univ.filter fun t : X × A × A => E t.1 t.2.1 t.2.2).filter fun t => t.2.2 = a).card =
      Nat.card {x // ∃ i, E x i a} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨t.2.1, ht.2 ▸ ht.1⟩
  · intro t ht t' ht' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
    obtain ⟨x, i, j⟩ := t
    obtain ⟨x', i', j'⟩ := t'
    simp only at h ht ht'
    subst h
    obtain ⟨h1, e1⟩ := ht
    obtain ⟨h2, e2⟩ := ht'
    rw [e1] at h1
    rw [e2] at h2
    rw [hg x i i' a h1 h2, e1, e2]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨(x, i, a), by simp [hi], rfl⟩

/-- The edges of a label graph starting at an atom are counted by their labels. -/
theorem card_edges_from [DecidableEq A] [∀ x i j, Decidable (E x i j)]
    (hf : ∀ x i j j', E x i j → E x i j' → j = j') (a : A) :
    ((Finset.univ.filter fun t : X × A × A => E t.1 t.2.1 t.2.2).filter fun t => t.2.1 = a).card =
      Nat.card {x // ∃ j, E x a j} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨t.2.2, ht.2 ▸ ht.1⟩
  · intro t ht t' ht' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
    obtain ⟨x, i, j⟩ := t
    obtain ⟨x', i', j'⟩ := t'
    simp only at h ht ht'
    subst h
    obtain ⟨h1, e1⟩ := ht
    obtain ⟨h2, e2⟩ := ht'
    rw [e1] at h1
    rw [e2] at h2
    rw [hf x a j j' h1 h2, e1, e2]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨(x, a, j), by simp [hj], rfl⟩

/-- **A weight that does not decrease along the edges of a balanced label graph is constant along them**: each label
gives at most one edge out of and into each atom, every atom has as many labels with an edge in as with an edge
out, and `w i ≤ w j` along every edge `i → j`; then `w i = w j` along every edge. -/
theorem eq_weights_of_balanced
    (hf : ∀ x i j j', E x i j → E x i j' → j = j') (hg : ∀ x i i' j, E x i j → E x i' j → i = i')
    (hdeg : ∀ a, Nat.card {x // ∃ j, E x a j} = Nat.card {x // ∃ i, E x i a})
    (w : A → ℕ) (hle : ∀ x i j, E x i j → w i ≤ w j) : ∀ x i j, E x i j → w i = w j := by
  classical
  set T := Finset.univ.filter fun t : X × A × A => E t.1 t.2.1 t.2.2 with hT
  have hsrc : ∑ t ∈ T, w t.2.1 = ∑ a, Nat.card {x // ∃ j, E x a j} * w a := by
    rw [← Finset.sum_fiberwise T (fun t => t.2.1) (fun t => w t.2.1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => w a) (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
      Finset.sum_const, smul_eq_mul, card_edges_from E hf a]
  have htgt : ∑ t ∈ T, w t.2.2 = ∑ a, Nat.card {x // ∃ i, E x i a} * w a := by
    rw [← Finset.sum_fiberwise T (fun t => t.2.2) (fun t => w t.2.2)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => w a) (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
      Finset.sum_const, smul_eq_mul, card_edges_into E hg a]
  have heq : ∑ t ∈ T, w t.2.1 = ∑ t ∈ T, w t.2.2 := by
    rw [hsrc, htgt]
    exact Finset.sum_congr rfl fun a _ => by rw [hdeg a]
  have hle' : ∀ t ∈ T, w t.2.1 ≤ w t.2.2 := fun t ht => hle t.1 t.2.1 t.2.2 (Finset.mem_filter.mp ht).2
  have hall := (Finset.sum_eq_sum_iff_of_le hle').mp heq
  intro x i j h
  exact hall (x, i, j) (by simp [hT, h])

/-- **Injective linear maps along the edges of a balanced label graph are bijective**: with finite-dimensional
spaces `V a` at the atoms and an injective linear map `V i → V j` along every edge `i → j`. -/
theorem bijective_of_balanced
    (hf : ∀ x i j j', E x i j → E x i j' → j = j') (hg : ∀ x i i' j, E x i j → E x i' j → i = i')
    (hdeg : ∀ a, Nat.card {x // ∃ j, E x a j} = Nat.card {x // ∃ i, E x i a})
    (V : A → Type) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)] [∀ a, FiniteDimensional ℂ (V a)]
    (t : ∀ x i j, E x i j → V i →ₗ[ℂ] V j) (hinj : ∀ x i j h, Function.Injective (t x i j h)) :
    ∀ x i j h, Function.Bijective (t x i j h) := by
  have hw := eq_weights_of_balanced E hf hg hdeg (fun a => Module.finrank ℂ (V a))
    (fun x i j h => LinearMap.finrank_le_finrank_of_injective (hinj x i j h))
  intro x i j h
  exact ⟨hinj x i j h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hw x i j h)).mp (hinj x i j h)⟩

end Balanced

end SymPlGH.Paper.Section15Steps
