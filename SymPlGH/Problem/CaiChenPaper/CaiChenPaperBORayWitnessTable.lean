module

public import SymPlGH.Problem.CaiChen.CaiChenPrimeBORayLabel
public import SymPlGH.Problem.Nonplanar.NonplanarRowRayClassCount
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalTypedRayRegistry
/-!
# Bounded marginal ray tables under paper-style BO

The semantic witness list and the source-paid row printer need a
class-capacity bound. Paper-style Block Orthogonality supplies that
bound directly, so their correctness does not require a finite-frame
certificate. The witness list itself remains a noncomputable choice.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open scoped Classical

end SymPlGH.Problem.CaiChen
