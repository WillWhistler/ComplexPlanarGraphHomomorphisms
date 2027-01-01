module

public import SymPlGH.Problem.Twin.TwinSplitMomentGauge
public import SymPlGH.Problem.UniformNeutralQuotient

/-!
# Charged lifts of a normalized twin quotient

Each directed edge carries one amplitude and one inverse amplitude.
The denominator is the physical twin-fibre size, so series
composition is exactly multiplication on the class matrices.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.TwinSplitDatum

open scoped Classical Matrix BigOperators

variable {q m : ℕ} {P : Presentation q} (D : TwinSplitDatum P m)

/-- Each oriented endpoint carries the charge of its physical colour. -/
def chargedEdge (t : ℕ) (A : Matrix (Fin m) (Fin m) P.field.K) :
    Matrix (Fin q) (Fin q) P.field.K :=
  Matrix.of fun i j => (D.amplitude i / D.amplitude j) * A (D.classOf i) (D.classOf j) / (t : P.field.K)

end SymPlGH.GHStatement.TwinSplitDatum
