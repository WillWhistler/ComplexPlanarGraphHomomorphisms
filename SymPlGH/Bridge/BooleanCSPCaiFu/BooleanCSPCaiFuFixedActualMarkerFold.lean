module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualForeignCount
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# Bounded semantic trace of fixed actual ternary insertions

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
  (table : (Fin 3 → Fin 2) → P.K)
  {small : ℕ}
  (actual : PaletteFormalBoundary
    (caiFuBoundedCopyPalette P.palette.right small)
    (fun _ : Fin 3 => false))
  (scalar : P.K) (hscalar : scalar ≠ 0)
  (htable : ∀ ports : Fin 3 → Fin 2,
    actual.sourceValue ports = scalar * table ports)

/-- The source-bound-independent semantic state after a framed list
of unit markers. -/
noncomputable def caiFuActualStateAfter
    (initial : CaiFuActualHost P table small)
    (markers : List Unit) : CaiFuActualHost P table small :=
  stateAfter
    (fun pair : CaiFuActualHost P table small × Unit =>
      pair.1.step P table actual scalar hscalar htable)
    initial markers

/-- The exact step client for a costed threaded marker fold. -/
noncomputable def caiFuActualMarkedStepProgram :
    Complexity.Structured.Program
      (CaiFuActualHost P table small × Unit)
      (CaiFuActualHost P table small)
      (stepInputEncoding (caiFuActualHostBitEncoding P table small)
        unitBitEncoding)
      (caiFuActualHostBitEncoding P table small) :=
  (caiFuActualGuardedStepProgram P table actual scalar hscalar htable).comp
    (Complexity.Structured.projectFirst
      (caiFuActualHostBitEncoding P table small) unitBitEncoding)

/-- The marked step program performs one replacement step on the host. -/
@[simp] theorem caiFuActualMarkedStepProgram_run
    (input : CaiFuActualHost P table small × Unit) :
    (caiFuActualMarkedStepProgram P table actual scalar hscalar htable).run
      input = input.1.step P table actual scalar hscalar htable := rfl

end SymPlGH.Bridge
