module

public import SymPlGH.Problem.Projecting.ProjectingSpiderChainSmall
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Splitting the last colour of a finite chain

A chain assignment on `n + 1` internal vertices is a prefix
assignment on `n` vertices and one final colour. This reindexing
retains all assignments even when the colour type is empty.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

open scoped BigOperators

variable {A K : Type}

/-- A sum over words of length `n + 1` splits into a sum over the final letter and the initial
    word. -/
theorem sum_snoc_assignments [Fintype A] [AddCommMonoid K] (n : ℕ)
    (f : (Fin (n + 1) → A) → K) :
    (∑ y : Fin (n + 1) → A, f y) =
      ∑ final : A, ∑ initial : Fin n → A,
        f (Fin.snoc initial final) := by
  classical
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) => A)
  calc
    (∑ y : Fin (n + 1) → A, f y) =
        ∑ p : A × (Fin n → A), f (e p) := by
      symm
      apply Fintype.sum_equiv e
      intro p
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      rfl

/-- The colour immediately after a prefix index is in the prefix,
except at its final index, where it is the appended colour. -/
theorem snoc_next (n : ℕ) (initial : Fin n → A)
    (final : A) (t : Fin n) :
    Fin.snoc (α := fun _ : Fin (n + 1) => A)
      initial final (⟨t.val + 1, by omega⟩ : Fin (n + 1)) =
      if h : t.val + 1 < n then
        initial ⟨t.val + 1, h⟩
      else final := by
  split_ifs with h
  · have heq : (⟨t.val + 1, by omega⟩ : Fin (n + 1)) =
        Fin.castSucc (⟨t.val + 1, h⟩ : Fin n) := by
      apply Fin.ext
      rfl
    rw [heq, Fin.snoc_castSucc]
  · have hv : t.val + 1 = n := by omega
    have heq : (⟨t.val + 1, by omega⟩ : Fin (n + 1)) =
        Fin.last n := by
      apply Fin.ext
      simpa using hv
    rw [heq, Fin.snoc_last]

/-- One triangle kernel in a chain with `n` internal vertices and
`n + 1` ordered outputs. -/
def chainRow (T : A → A → A → K) (n : ℕ)
    (outer : Fin (n + 1) → A) (inner : Fin n → A)
    (t : Fin n) : K :=
  T (inner t) (outer t.castSucc)
    (if h : t.val + 1 < n then
      inner ⟨t.val + 1, h⟩
    else outer (Fin.last n))

/-- The output tuple for the prefix chain after its final internal
colour has been exposed. -/
def chainPrefixOuter (n : ℕ)
    (outer : Fin (n + 2) → A) (final : A) :
    Fin (n + 1) → A :=
  Fin.snoc (α := fun _ : Fin (n + 1) => A)
    (fun t : Fin n => outer t.castSucc.castSucc) final

/-- Removing the final triangle leaves the prefix chain and its new
terminal colour. -/
theorem chainRows_snoc [CommMonoid K]
    (T : A → A → A → K) (n : ℕ)
    (outer : Fin (n + 2) → A)
    (initial : Fin n → A) (final : A) :
    (∏ t : Fin (n + 1),
      chainRow T (n + 1) outer
        (Fin.snoc (α := fun _ : Fin (n + 1) => A)
          initial final) t) =
      (∏ t : Fin n,
        chainRow T n (chainPrefixOuter n outer final) initial t) *
        T final (outer (Fin.last n).castSucc)
          (outer (Fin.last (n + 1))) := by
  rw [Fin.prod_univ_castSucc]
  have hprefix (t : Fin n) :
      chainRow T (n + 1) outer
          (Fin.snoc (α := fun _ : Fin (n + 1) => A)
            initial final) t.castSucc =
        chainRow T n (chainPrefixOuter n outer final) initial t := by
    have hlt : t.val + 1 < n + 1 := by omega
    simp [chainRow, chainPrefixOuter, hlt,
      Fin.snoc_castSucc, snoc_next]
  have hlast :
      chainRow T (n + 1) outer
          (Fin.snoc (α := fun _ : Fin (n + 1) => A)
            initial final) (Fin.last n) =
        T final (outer (Fin.last n).castSucc)
          (outer (Fin.last (n + 1))) := by
    simp [chainRow, Fin.val_last, Fin.snoc_last]
  rw [hlast]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.prod_congr rfl
  intro t _
  exact hprefix t

end SymPlGH.ProjectingSpider
