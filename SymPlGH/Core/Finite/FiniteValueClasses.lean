module

public import Mathlib

/-!
# Canonical classes of a finite value table

Each fibre of a finite table is labelled by its least domain index.
The labels are equal exactly when the table values are equal. This
lets finite block arguments use a concrete index without numbering
the distinct values or assuming the domain is inhabited.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical

variable {d : ℕ} {α : Type*}

/-- The least colour with the same value, the canonical representative of the value class. -/
noncomputable def finiteValueClass
    (values : Fin d → α) (colour : Fin d) : Fin d :=
  (Finset.univ.filter
    (fun other => values other = values colour)).min'
      ⟨colour, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl⟩⟩

/-- A colour and its value class have the same value. -/
theorem finiteValueClass_value
    (values : Fin d → α) (colour : Fin d) :
    values (finiteValueClass values colour) =
      values colour := by
  exact (Finset.mem_filter.mp
    (Finset.min'_mem
      (Finset.univ.filter
        (fun other => values other = values colour))
      ⟨colour, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, rfl⟩⟩)).2

/-- Two indices have the same value class exactly when the table has the same value at them. -/
theorem finiteValueClass_eq_iff
    (values : Fin d → α) (first second : Fin d) :
    finiteValueClass values first =
      finiteValueClass values second ↔
    values first = values second := by
  constructor
  · intro heq
    calc
      values first = values (finiteValueClass values first) :=
        (finiteValueClass_value values first).symm
      _ = values (finiteValueClass values second) := by rw [heq]
      _ = values second := finiteValueClass_value values second
  · intro heq
    simp only [finiteValueClass, heq]

end SymPlGH
