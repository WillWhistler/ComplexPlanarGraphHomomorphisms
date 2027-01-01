module

public import SymPlGH.Problem.Ordered.OrderedGraphPrimitives
public import Mathlib
public import SymPlGH.Problem.IsolateWeightTransfer
public import SymPlGH.Problem.Ising.IsingLayerFactorization
public import SymPlGH.Problem.TensorValue
public import SymPlGH.Problem.Twin.TwinChargedQuotient

/-!
# Neutral class tables on a physical charged triangle

Three oriented charged edges have one incoming and one
outgoing amplitude at every terminal. A component mask restricts
the value to a single return component.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open SymPlGH.GHStatement
open scoped Classical Matrix

variable {q m : ℕ} {P : Presentation q} (D : TwinSplitDatum P m)
variable {I : Type} (component : Fin m → I)

/-- The mask of the pairs of classes in the same component. -/
def classComponentMask : Matrix (Fin q) (Fin q) P.field.K :=
  Matrix.of fun i j => if component (D.classOf i) = component (D.classOf j) then 1 else 0

end SymPlGH.SheetSelector
