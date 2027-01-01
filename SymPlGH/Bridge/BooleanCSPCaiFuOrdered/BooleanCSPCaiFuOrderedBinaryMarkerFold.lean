module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryForeignCount
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Bounded semantic trace of fixed actual binary insertions

Each marker invokes the same guarded standard-TM2 step.  The literal
appended-label count falls by one per positive step, and a list whose
length is the initial count reaches a zero-foreign physical host.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold

variable (P : Presentation 2)
  (table : (Fin 2 → Fin 2) → P.K)
  {small : ℕ}
  (actual : PaletteFormalBoundary
    (caiFuBoundedEQcPalette P.palette.right small)
    (fun _ : Fin 2 => false))
  (scalar : P.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 2 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

/-- The source-bound-independent semantic state after a framed list
of unit markers. -/
noncomputable def caiFuEQcBinaryStateAfter
    (initial : CaiFuEQcBinaryHost P table small)
    (markers : List Unit) : CaiFuEQcBinaryHost P table small :=
  stateAfter
    (fun pair : CaiFuEQcBinaryHost P table small × Unit =>
      pair.1.step P table actual scalar hscalar htable)
    initial markers

/-- The exact step client for a costed threaded marker fold. -/
noncomputable def caiFuEQcBinaryMarkedStepProgram :
    Complexity.Structured.Program
      (CaiFuEQcBinaryHost P table small × Unit)
      (CaiFuEQcBinaryHost P table small)
      (stepInputEncoding (caiFuEQcBinaryHostBitEncoding P table small)
        unitBitEncoding)
      (caiFuEQcBinaryHostBitEncoding P table small) :=
  (caiFuEQcBinaryGuardedStepProgram P table actual scalar hscalar htable).comp
    (Complexity.Structured.projectFirst
      (caiFuEQcBinaryHostBitEncoding P table small) unitBitEncoding)

/-- The marked step program performs one replacement step. -/
@[simp] theorem caiFuEQcBinaryMarkedStepProgram_run
    (input : CaiFuEQcBinaryHost P table small × Unit) :
    (caiFuEQcBinaryMarkedStepProgram P table actual scalar hscalar htable).run
      input = input.1.step P table actual scalar hscalar htable := rfl

end SymPlGH.Bridge
