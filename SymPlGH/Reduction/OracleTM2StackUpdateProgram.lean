module

public import SymPlGH.Reduction.OracleTM2StackWriteProgram
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical push and pop on a fixed machine stack

These programs use the dependent finite-table selector and updater. They
preserve every stack other than the fixed target, and implement the exact
stack transformations used by TM2 instructions.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Push one supplied alphabet symbol onto a fixed stack. -/
noncomputable def stackPushProgram (m : OracleTM2)
    (k : m.core.tm.K) :
    Program
      (((j : m.core.tm.K) → List (m.core.tm.Γ j)) ×
        m.core.tm.Γ k)
      ((j : m.core.tm.K) → List (m.core.tm.Γ j))
      (prodBitEncoding (stackBitEncoding m)
        (symbolBitEncoding m k))
      (stackBitEncoding m) := by
  let S := stackBitEncoding m
  let A := symbolBitEncoding m k
  let old : Program _ _ (prodBitEncoding S A) S :=
    projectFirst S A
  let symbol : Program _ _ (prodBitEncoding S A) A :=
    projectSecond S A
  let oldWord : Program _ _ (prodBitEncoding S A)
      (listBitEncoding A) :=
    (m.stackReadProgram k).comp old
  let newWord : Program _ _ (prodBitEncoding S A)
      (listBitEncoding A) :=
    (consFramedList A).comp (symbol.fanout oldWord)
  exact (m.stackWriteProgram k).comp (old.fanout newWord)

/-- The push program puts `symbol` on top of stack `k` and leaves the other stacks unchanged. -/
@[simp] theorem stackPushProgram_run (m : OracleTM2)
    (k : m.core.tm.K)
    (values : (j : m.core.tm.K) → List (m.core.tm.Γ j))
    (symbol : m.core.tm.Γ k) :
    (m.stackPushProgram k).run (values, symbol) =
      Function.update values k (symbol :: values k) := by
  simp [stackPushProgram]

/-- Pop the optional top symbol of a fixed stack, retaining every other
stack. State changes made by the TM2 instruction are handled separately. -/
noncomputable def stackPopProgram (m : OracleTM2)
    (k : m.core.tm.K) :
    Program
      ((j : m.core.tm.K) → List (m.core.tm.Γ j))
      ((j : m.core.tm.K) → List (m.core.tm.Γ j))
      (stackBitEncoding m) (stackBitEncoding m) :=
  (m.stackWriteProgram k).comp
    ((Program.identity (stackBitEncoding m)).fanout
      (m.stackTailProgram k))

/-- The pop program removes the top of stack `k`. -/
@[simp] theorem stackPopProgram_run (m : OracleTM2)
    (k : m.core.tm.K)
    (values : (j : m.core.tm.K) → List (m.core.tm.Γ j)) :
    (m.stackPopProgram k).run values =
      Function.update values k (values k).tail := by
  simp [stackPopProgram]

end PlanarHom.Complexity.OracleTM2
