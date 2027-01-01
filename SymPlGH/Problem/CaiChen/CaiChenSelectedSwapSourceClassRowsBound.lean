module

public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapSourceProgram

/-!
# Size of the selected-coordinate class seed list

The source program transports one support frame, computes a fresh
type cache, and prints class representatives in the original order.
The final inverse row permutation preserves the representative count.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The physical class seed list contains at most one row for each
domain value at the selected coordinate. The bound holds on every
encoded input. -/
theorem selectedSwapSourceClassRowsProgram_count_le
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (source : SelectedSwapSource Context d)
    (classId : Fin d) :
    ((selectedSwapSourceClassRowsProgram
      contextEncoding d default operation arity support label
      oracle reset).run (source, classId)).length ≤ d := by
  rw [selectedSwapSourceClassRowsProgram_run]
  rcases (selectedSwapFrameCacheProgram contextEncoding d
    default operation arity support label oracle reset).run
      source with ⟨⟨context, positions⟩,
        ⟨⟨markers, rows⟩, cache⟩⟩
  rw [numericSwapSequenceOriginalClassRowsProgram_run,
    numericInverseSwapSequenceRowsProgram_run,
    List.length_map]
  exact classRepresentativeRowProgram_count_bound
    (numericSwapSequenceContextEncoding contextEncoding)
    d default operation
    (numericSwapSequenceArity arity)
    (NumericSwapSequenceSupport d default arity support)
    (numericSwapSequenceLabel d default arity label)
    (numericSwapSequenceClassLabelOracle
      contextEncoding d default arity support label oracle)
    (context, positions) markers rows cache classId

end SymPlGH.Problem.CaiChen
