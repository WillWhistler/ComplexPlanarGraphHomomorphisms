module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWRegularThreeDiagonalInterpolation
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyReverseIncidence
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceAdaptiveHardness

/-!
# Regular Figure 4.2 hardness on the unrestricted planar CSP source

The F₂ palette has physical equality rows of arity zero through five.
The checked reverse-incidence compiler reads every such row as a CSP
variable and keeps the right generator's ordered ports and planar
rotation. This transports the paid regular Lemma 38 hard source to the
unrestricted complete-incidence CSP input; it makes no EQ₄-only
promise about the finisher's output queries.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable (P : Presentation 2) (a b : P.K)

private noncomputable abbrev single :=
  caiFuGWBinarySinglePresentation P (guoWilliamsGenerator a b)

end SymPlGH.Bridge
