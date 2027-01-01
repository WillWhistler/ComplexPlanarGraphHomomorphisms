module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneUnarySymmetricMixedTerminal
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricTernaryEncodedHard
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricUnaryMixedEmbedding
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramNonsingularResource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGramCircleNormalization
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyLeftResource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedCopyReverseIncidence
public import SymPlGH.Diagram.OrderedGadgetCorollaCoordinateMachine
public import SymPlGH.Reduction.StructuredFiniteQueryRecodeValues
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuNamedBinaryMixedTerminal

/-!
# Cai–Fu Theorem 3.11(A), binary and uniform named-row entry

A named nonproduct binary is already an actual boundary. The same
nonsingular-Gram printer, symmetric ternary mixed query, and reverse
incidence used for higher arities apply without a new binary gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact

/-- Reindexing an ordered table along an equality of arities leaves
its singleton language literally equal, including its dependent
ordered table. -/
theorem caiFuOneTableLanguage_cast_arity
    {K : Type} {m n : ℕ}
    (table : (Fin m → Fin 2) → K) (h : m = n) :
    caiFuOneTableLanguage
        (fun bits : Fin n → Fin 2 => table (bits ∘ Fin.cast h)) =
      caiFuOneTableLanguage table := by
  cases h
  simp

end SymPlGH.Bridge
