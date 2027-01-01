module

public import SymPlGH.Diagram.ClosedBipartitePorts
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Data.List.MinMax
public import Mathlib.Tactic.DSimpPercent
/-!
# Public rank and one-point cover lemmas for shore vertices

Recovered rows enumerate each shore's vertices in increasing order.
Appending one vertex of a given colour leaves every old row number
unchanged and places that vertex last. The generic finite-order
lemmas here keep this fact separate from splice-specific geometry.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode

open scoped Classical

/-- The inverse increasing enumeration of a finite linear order is
the number of elements strictly below the selected element. -/
theorem orderIsoFinOfCardEq_symm_val_eq_card_lt
    (α : Type) [LinearOrder α] [Fintype α] (x : α) :
    ((Fintype.orderIsoFinOfCardEq α rfl).symm x).val =
      Nat.card {y : α // y < x} := by
  classical
  let e := Fintype.orderIsoFinOfCardEq α rfl
  let sube : {i : Fin (Fintype.card α) // i < e.symm x} ≃
      {y : α // y < x} :=
    e.toEquiv.subtypeEquiv (by
      intro i
      change i < e.symm x ↔ e i < x
      simpa only [e.apply_symm_apply] using
        (e.lt_iff_lt (x := i) (y := e.symm x)).symm)
  have hcard := Fintype.card_congr sube
  have hfin : Fintype.card
      {i : Fin (Fintype.card α) // i < e.symm x} =
        (e.symm x).val := by
    rw [Fintype.card_subtype]
    have hset : ({i : Fin (Fintype.card α) | i < e.symm x} : Finset _) =
        Finset.Iio (e.symm x) := by
      ext i
      simp
    rw [hset]
    exact Fin.card_Iio (e.symm x)
  rw [Nat.card_eq_fintype_card]
  exact hfin.symm.trans hcard

end SymPlGH.Diagram.ShapeCode
