module

public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.TestedFeatureSquarePadding
/-!
# Complete independently selected pivot rows and columns

The accepted sample positions are increasing in the tested trace, while
the pivot columns are only injective in the supplied coordinate list.
These two injections can be extended independently to full orders of
the same padded square. Their first `k` positions are exactly the
selected physical indices. The complement order is semantic and is
not asserted to be the compact builder's scan order.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Two injections of a common finite pivot prefix into the same square
can be completed to independent row and column orders with one common
residual index type. -/
noncomputable def completePivotOrders
    {k n : ℕ}
    (rowPosition columnPosition : Fin k ↪ Fin n) :
    let residual := (Set.range rowPosition)ᶜ
    (Sum (Fin k) residual ≃ Fin n) ×
      (Sum (Fin k) residual ≃ Fin n) := by
  classical
  let rowSet : Set (Fin n) := Set.range rowPosition
  let columnSet : Set (Fin n) := Set.range columnPosition
  have hrowCard : Fintype.card rowSet = k := by
    simpa using (Fintype.card_range rowPosition)
  have hcolumnCard : Fintype.card columnSet = k := by
    simpa using (Fintype.card_range columnPosition)
  have hcomplCard :
      Fintype.card (rowSetᶜ : Set (Fin n)) =
        Fintype.card (columnSetᶜ : Set (Fin n)) := by
    rw [Fintype.card_compl_set rowSet,
      Fintype.card_compl_set columnSet,
      hrowCard, hcolumnCard]
  let complementEquiv :
      (rowSetᶜ : Set (Fin n)) ≃
        (columnSetᶜ : Set (Fin n)) :=
    Fintype.equivOfCardEq hcomplCard
  exact ⟨
    (Equiv.sumCongr
      (Equiv.ofInjective rowPosition rowPosition.injective)
      (Equiv.refl _)).trans (Equiv.Set.sumCompl rowSet),
    (Equiv.sumCongr
      (Equiv.ofInjective columnPosition columnPosition.injective)
      complementEquiv).trans (Equiv.Set.sumCompl columnSet)⟩

/-- The completed pivot order extends the given row positions. -/
@[simp] theorem completePivotOrders_row_prefix
    {k n : ℕ}
    (rowPosition columnPosition : Fin k ↪ Fin n)
    (i : Fin k) :
    (completePivotOrders rowPosition columnPosition).1
      (Sum.inl i) = rowPosition i := by
  classical
  simp [completePivotOrders]

/-- The completed column order begins with the selected pivot columns. -/
@[simp] theorem completePivotOrders_column_prefix
    {k n : ℕ}
    (rowPosition columnPosition : Fin k ↪ Fin n)
    (i : Fin k) :
    (completePivotOrders rowPosition columnPosition).2
      (Sum.inl i) = columnPosition i := by
  classical
  simp [completePivotOrders]

end SymPlGH.Bridge
