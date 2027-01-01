module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceFiniteFrameFP
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Unary tensor-product Boolean CSPs on encoded planar incidence inputs

The unary tensor-product subfamily of Cai–Fu's product class has
local signatures that are scalars times products of unary functions.
For a checked CSP, a source-paid aggregation program can collect a
scalar and two total weights per variable. The fixed-field backend
sums each pair and multiplies those sums. The local factorization and
the costed global aggregation are stated separately; this module
proves the exact polynomial-time backend once both are supplied.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- Every local signature is a scalar times a product of unary
factors on its ordered ports. This is a concrete subfamily of the
Boolean product-type signatures. -/
def FixedLanguageUnaryTensorProduct : Prop :=
  ∀ label : Fin language.signatureCount,
    ∃ (scalar : P.K)
      (factor : Fin (language.arity label) → Fin 2 → P.K),
      ∀ assignment : Fin (language.arity label) → Fin 2,
        language.signature label assignment =
          scalar * ∏ port, factor port (assignment port)

/-- A fixed source-wide aggregation compiler. The packet contains
one exact scalar and one pair `(weight at 0, weight at 1)` per source
variable, in source variable order. The semantic equality records
the global factorization; local product membership alone does not
assert a costed aggregation program. -/
structure FixedLanguageUnaryProductCompiler where
  member : FixedLanguageUnaryTensorProduct P language
  packetProgram : Program RawInstance
    (P.K × List (P.K × P.K))
    RawInstance.complexityBitEncoding
    (prodBitEncoding P.bitEncoding
      (listBitEncoding
        (prodBitEncoding P.bitEncoding P.bitEncoding)))
  variableCount : ∀ (code : RawInstance)
      (_hwell : code.WellFormed language.toIndexedArityFamily),
    (packetProgram.run code).2.length = code.variableCount
  represented : ∀ (code : RawInstance)
      (hwell : code.WellFormed language.toIndexedArityFamily),
    (code.denoteWeighted language hwell).partitionFunction =
      (packetProgram.run code).1 *
        (((packetProgram.run code).2.map
          (fun weights => weights.1 + weights.2)).prod)

end SymPlGH.Bridge
