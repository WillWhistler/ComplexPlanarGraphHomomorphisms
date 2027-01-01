module

public import SymPlGH.Statement.LagrangeRecoveryVectorProgram
public import SymPlGH.Core.Finite.FiniteLagrangePowerRecovery
public import SymPlGH.Bridge.Challenge.ChallengeReduction

/-!
# Semantic finite-query reduction for a supplied moment pencil

The nodes are a physically ordered list in one fixed presented field.
The query at exponent `k` returns the `k`th power moment of unknown
class counts. Lagrange coefficient rows recover those counts in the
same node order. A postprocessor specifies the desired natural answer.
This file assumes the planar queries and their moment equation; it
does not claim that a pencil or any query gadget is available.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)

end SymPlGH.Reduction.Exact
