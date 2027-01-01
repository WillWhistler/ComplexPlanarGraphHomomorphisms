module

public import SymPlGH.Bridge.VariableLabelGroupedPositionTable
public import SymPlGH.Complexity.Structured.FiniteLabelGroupedOccurrences

/-!
# Numeric and typed finite-label grouping agree

The fixed-label grouping lemmas use `Fin v` labels. The uniform TM2
uses binary naturals with an input-dependent unary bound. On bounded
rows, the printed occurrence sequence is exactly the numeric image of
the typed grouping sequence, so block semantics can be reused without
identifying a family of fixed-`v` machines with one uniform machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

/-- Retype each bounded binary label as `Fin bound`. This is a
semantic retyping; the uniform machine still reads the original
numeric row and unary bound. -/
def boundedNumericIncidenceToFin
    (incidence : List ℕ) (bound : ℕ)
    (hbound : ∀ label ∈ incidence, label < bound) :
    List (Fin bound) :=
  incidence.pmap (fun label hmem =>
    (⟨label, hmem⟩ : Fin bound)) hbound

/-- Converting a bounded incidence list to `Fin` values and back recovers it. -/
@[simp] theorem boundedNumericIncidenceToFin_map_val
    (incidence : List ℕ) (bound : ℕ)
    (hbound : ∀ label ∈ incidence, label < bound) :
    (boundedNumericIncidenceToFin incidence bound hbound).map
        Fin.val = incidence := by
  unfold boundedNumericIncidenceToFin
  rw [List.map_pmap]
  change List.pmap (fun label _ => label) incidence hbound =
    incidence
  simpa only [id_eq, List.map_id] using
    (List.pmap_eq_map (f := id) hbound)

end SymPlGH.Bridge
