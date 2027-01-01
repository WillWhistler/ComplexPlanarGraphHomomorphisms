module

public import SymPlGH.Bridge.Group.GroupActualPhysicalProductStep
/-!
# Exact ordered product table of the actual physical fold

The product box reads the rightmost host label first. Its repeated
contractions therefore compute the reverse ordered group product
of the physical boundary word. Finite tuple reindexing keeps the
coefficient-one scalar table explicit.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {G F : Type} [Group G] [Field F] {d : ℕ}

/-- Expand a finite sum over ordered words by its last port. -/
theorem sum_fin_snoc {α : Type} [Fintype α] (n : ℕ)
    (f : (Fin (n+1) → α) → F) :
    (∑ word : Fin (n+1) → α, f word) =
      ∑ earlier : Fin n → α, ∑ last : α,
        f (Fin.snoc earlier last) := by
  let e : ((Fin n → α) × α) ≃ (Fin (n+1) → α) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => α))
  calc
    (∑ word : Fin (n+1) → α, f word) =
        ∑ pair : (Fin n → α) × α, f (e pair) := by
      symm
      exact Fintype.sum_equiv e (fun pair => f (e pair)) f (by intro pair; rfl)
    _ = ∑ earlier : Fin n → α, ∑ last : α,
          f (Fin.snoc earlier last) := by
      simp only [Fintype.sum_prod_type]
      rfl

/-- Expand a two-port internal word in the box's ordered input
labels. -/
theorem sum_fin_two {α : Type} [Fintype α]
    (f : (Fin 2 → α) → F) :
    (∑ middle : Fin 2 → α, f middle) =
      ∑ x : α, ∑ y : α, f ![x,y] := by
  let e : (Fin 2 → α) ≃ α × α :=
    piFinTwoEquiv (fun _ => α)
  calc
    (∑ middle : Fin 2 → α, f middle) =
        ∑ pair : α × α, f (e.symm pair) := by
      symm
      exact Fintype.sum_equiv e.symm
        (fun pair => f (e.symm pair)) f (by intro pair; rfl)
    _ = ∑ x : α, ∑ y : α, f ![x,y] := by
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      congr 1

end SymPlGH.Bridge
