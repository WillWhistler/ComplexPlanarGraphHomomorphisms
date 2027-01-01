module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAllOccurrenceFixedTableQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedAllOccurrenceActualResource
/-!
# Even-support source specialization of the fixed-table query

The published zero-vacuum even-support hypothesis supplies the actual
double-one binary resource. The whole-instance paid query therefore
computes the simultaneous fixed transformed-table value from the
original right palette, with no independent gadget premise.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact
open SymPlGH.Core.CaiFu

/-- A nonzero even-support boundary with zero vacuum pays the exact
fixed-table normalization query for every named target signature and
in-range adjacent-sector list. The selected source point provides
the nonzero scalar for the one actual binary resource. -/
theorem caiFuOrderedAllOccurrenceFixedTablesQuery_of_evenSupport
    (P : Presentation 2) [CharZero P.K]
    (small arity : ℕ) (hone : 1 ≤ small)
    (source : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin arity => false))
    (nonzero : ∃ bits, source.sourceValue bits ≠ 0)
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (evenSupport : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 0) :
    ∃ point : Fin arity → Fin 2,
      source.sourceValue point ≠ 0 ∧
      ∀ (targetLabel : Fin
        (P.palette.right ++ [caiFuScaledDoubleOneSignature
          (source.sourceValue point)]).length)
        (selectedEdges : List ℕ)
        (_hedges : ∀ edge ∈ selectedEdges,
          edge + 1 <
            ((P.palette.right ++ [caiFuScaledDoubleOneSignature
              (source.sourceValue point)]).get targetLabel).arity),
        Nonempty (StructuredFiniteQuery
          (caiFuEQcRawSourceBitEncoding
            (P.palette.right ++ [caiFuScaledDoubleOneSignature
              (source.sourceValue point)]))
          (caiFuEQcRawSourceBitEncoding P.palette.right)
          P.bitEncoding P.bitEncoding
          (caiFuOrderedAllOccurrenceFixedTablesValue
            (P.palette.right ++ [caiFuScaledDoubleOneSignature
              (source.sourceValue point)])
            targetLabel selectedEdges)
          (caiFuEQcRawValue P.palette.right)) := by
  let pin := caiFuBoundedEQcZeroPin P.palette.right small
  let gate := caiFuBoundedEQcEvenParity P.palette.right small 1 hone
  obtain ⟨point, actual, hpoint, hactual⟩ :=
    caiFuActual_zeroVacuum_evenDoubleOne
      (caiFuBoundedEQcPalette P.palette.right small)
      pin gate arity source nonzero vacuumZero evenSupport
  refine ⟨point, hpoint, ?_⟩
  intro targetLabel selectedEdges hedges
  exact ⟨caiFuOrderedAllOccurrenceFixedTablesActualResourceQuery P
    (source.sourceValue point) hpoint actual hactual
    targetLabel selectedEdges hedges⟩

end SymPlGH.Bridge
