module

public import SymPlGH.Problem.CaiChen.CaiChenUniformDescentSourcePaidFold
public import SymPlGH.Problem.CaiChen.CaiChenValidPacketGuard
public import SymPlGH.Problem.CaiChen.CaiChenUniformDescentConsumer
public import SymPlGH.Problem.CaiChen.CaiChenPriorClassPhysicalRecord
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarSourceProgram
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarSemanticPath
/-!
# One indexed packet-stack construction step

A stage stores exactly the completed packet levels below its index.
One certified descent entry advances the physical stack program by
one index. Guarded scalar evaluation at the new index uses only the
resulting valid stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A valid source-paid stack containing exactly the packet levels
strictly below `level`. -/
def IsSourcePaidPacketStage
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L) (level : ℕ)
    (stack : OriginalMarginalPacketStack P L) : Prop :=
  IsSourcePaidOriginalMarginalPacketStack P L fallback
    operation input stack ∧ stack.length = level

end SymPlGH.Problem.CaiChen
