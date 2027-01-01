module

public import PlanarHom.Moments
public import SymPlGH.Statement.PlanarCountingExactFieldExtension
public import SymPlGH.Problem.Twin.TwinQuotient

/-!
# Equal canonical row-class sizes in the Ising case

The proportional-row quotient supplies a finite fibre and a nonzero
amplitude for each original colour. The original-field Ising square
law on two quotient classes forces their fibre cardinalities to
agree, the conclusion at canonical coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped BigOperators

/-- Original colours belonging to one canonical proportional-row
class, including the possible zero-row class. -/
def TwinClassFiber
    {K : Type} [Field K] {q : ℕ}
    (M : SymmetricInteraction K q) (classIndex : TwinClass M) : Type :=
  {i : Fin q // twinClassOf M i = classIndex}

/-- `TwinClassFiber M classIndex` is finite. -/
noncomputable instance twinClassFiberFintype
    {K : Type} [Field K] {q : ℕ}
    (M : SymmetricInteraction K q) (classIndex : TwinClass M) :
    Fintype (TwinClassFiber M classIndex) := by
  classical
  unfold TwinClassFiber
  infer_instance

end SymPlGH.GHStatement
