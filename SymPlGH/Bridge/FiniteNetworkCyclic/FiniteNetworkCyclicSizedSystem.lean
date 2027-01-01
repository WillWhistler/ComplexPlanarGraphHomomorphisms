module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicLinearRows
public import SymPlGH.Encoding.UnaryNatural

/-!
# Dimension-paid fixed-cyclic systems

A variable-size linear solver that prints an explicit offset vector
needs its input encoding to pay for the declared variable count. The
same `SystemWord` has a unary dimension encoding here; its rows keep
binary variable indices, coefficients and targets. Solution semantics
are unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH

abbrev FiniteNetworkCyclicSizedSystem.N := natBitEncoding
open FiniteNetworkCyclicSizedSystem
abbrev FiniteNetworkCyclicSizedSystem.Pair := prodBitEncoding N N
abbrev FiniteNetworkCyclicSizedSystem.Equation := prodBitEncoding
  (listBitEncoding Pair) N

/-- The variable count is unary, while every row field stays binary. -/
noncomputable abbrev sizedSystemEncoding :
    BitEncoding SystemWord :=
  prodBitEncoding unaryNatBitEncoding
    (listBitEncoding Equation)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
