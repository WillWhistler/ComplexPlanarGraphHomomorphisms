module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710PlanarQuery

/-!
# Actual finite-language resources for Cai–Fu Corollary 7.10

The numeric target language used by the planar unary-leaf printer
contains no formal signature beyond an actual ternary table and the
three positive unary resources `[1,0]`, `[1,1]`, `[1,-1]`. Its last
label duplicates `[1,0]` to reuse the four-label Corollary 7.6
printer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]

/-- A concrete signature is carried by some physical label of a
finite weighted CSP language, including its arity and ordered table. -/
def CaiFuSignatureInLanguage
    (language : WeightedLanguage K 2)
    {arity : ℕ} (table : (Fin arity → Fin 2) → K) : Prop :=
  ∃ label : Fin language.signatureCount,
    ∃ h : language.arity label = arity,
      ∀ bits : Fin arity → Fin 2,
        language.signature label
          (fun port => bits (Fin.cast h port)) = table bits

end SymPlGH.Bridge
