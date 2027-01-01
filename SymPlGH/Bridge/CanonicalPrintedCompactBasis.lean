module

public import SymPlGH.Bridge.CanonicalMatrixCoordinateOrder
public import SymPlGH.Bridge.FixedGeneratorActionTableLookup
public import SymPlGH.Core.BoundedMonomialSuppliedActionTable
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.ExactPivotCompactBasis
public import SymPlGH.Core.AffinePolynomialClosure
/-!
# Canonical printed action tables for the compact basis

The matrix-coordinate order is complete and fixed. The bounded
feature order is decoded from the uniform source-paid raw-row writer,
and the generator order is a fixed finite list. The action matrices
are recovered from the standard-TM2 printed grid tables. These
resources instantiate the compact positive-word basis and
its span theorem without algebraic table-choice hypotheses.

The compact basis construction itself is a field-level algorithm;
this module identifies its input tables and orders with costed
writers, rather than claiming a costed implementation of the entire
dynamic basis search.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Statement

variable {X A : Type}
  [Fintype X] [DecidableEq X]
  [Fintype A] [BEq A] [LawfulBEq A]

/-- Certified supplied action matrices backed by the canonical
matrix-coordinate grid printer. -/
noncomputable def canonicalPrintedActionTable
    {d : ℕ} (P : Presentation d)
    (generators : A → Matrix X X P.K)
    (n : ℕ) :
    SuppliedBoundedMatrixActionTable n generators :=
  printedSuppliedBoundedMatrixActionTable P
    (canonicalMatrixCoordinates (X := X))
    (canonicalMatrixCoordinates_nodup (X := X))
    (canonicalMatrixCoordinates_cover (X := X))
    n generators

end SymPlGH.Bridge
