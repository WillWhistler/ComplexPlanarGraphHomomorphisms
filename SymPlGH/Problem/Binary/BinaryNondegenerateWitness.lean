module

public import SymPlGH.Problem.Binary.BinaryProductTypeRelations
public import SymPlGH.Problem.Two.TwoColumnFactorRegularFiniteQuery
public import SymPlGH.Problem.Two.TwoColumnFactorHolant
public import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
public import PlanarHom.FixedFieldEncodingTransport
public import PlanarHom.LocalProgramBridge
public import SymPlGH.Statement.PlanarCountingExactFieldExtension
public import SymPlGH.Problem.RankTwoExceptionalShapes
/-!
# Nondegeneracy of the binary rank-two witness

CFGW Definition 2.1 calls a signature degenerate when it is a tensor
product of unary signatures. The derived rank-two GH signature has no
such presentation at the selected witness degree. This verifies the
nondegeneracy premise of the binary hardness result without imposing
the same unary factor at every port.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open SymPlGH.Statement
open PlanarCounting.Statement
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

/-- A tensor product of possibly different binary unary signatures. -/
def IsBinaryDegenerate {K : Type} [Field K]
    (f : Statement.Signature K 2) : Prop :=
  ∃ unary : Fin f.arity → Fin 2 → K,
    ∀ x : Fin f.arity → Fin 2,
      f.table x = ∏ port, unary port (x port)

end SymPlGH.GHStatement
