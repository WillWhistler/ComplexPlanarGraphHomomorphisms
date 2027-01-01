module

public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateQueries
public import SymPlGH.Core.Finite.FiniteLagrangePowerRecovery
public import SymPlGH.Bridge.Challenge.ChallengeLagrangeRecoveryVector

/-!
# Machine recovery of exact CSP value-class counts

The candidate machine fixes a duplicate-free node order. Given the
exact partition values of its repeated-constraint queries in that
same order, the public-encoding recovery program computes every
class count. This identifies the arithmetic portion of the
finite-query reduction with the CSP semantics.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical BigOperators
open SymPlGH.Statement
open SymPlGH.Bridge

variable {d : ℕ}

end SymPlGH.Problem
