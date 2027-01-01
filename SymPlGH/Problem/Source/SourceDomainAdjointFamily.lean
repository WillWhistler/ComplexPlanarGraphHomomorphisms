module

public import SymPlGH.Problem.ConjugateEdgeInterpolation
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.Source.SourceTypedTransposeGramBatch

@[expose] public section

attribute [local simp] Function.swap

/-!
# Simultaneous adjoints of a typed binary label family

The fixed coefficient homomorphism gives a specialization at
each selected label. Transposition reverses each selected edge
and exchanges just that label's two endpoint policies.
-/

noncomputable section

namespace SymPlGH.TypedPendant

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Matrix

variable {Q W K : Type} [Field K] [Algebra ℚ K] {q b u dt dimension : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

end SymPlGH.TypedPendant
