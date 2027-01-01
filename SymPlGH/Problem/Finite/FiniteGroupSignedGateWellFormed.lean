module

public import SymPlGH.Problem.Finite.FiniteGroupSignedGateRaw
public import Mathlib.Tactic

/-!
# Well-formed signed charge-gate chains

The compiler's fresh boundary indices are valid when they start
after all existing variables. Each supplied gate template must name
a fixed-language relation with two probe ports after its support
scope. These are the exact resource hypotheses under which every
printed raw constraint passes the CSP arity and range checks.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

/-- A gate template names a language relation whose final two ports
are reserved for the probe input and output. -/
def SignedGateTemplate.Compatible
    (family : IndexedArityFamily)
    (template : SignedGateTemplate) : Prop :=
  ∃ hlabel : template.1 < family.signatureCount,
    family.arity ⟨template.1, hlabel⟩ =
      template.2.length + 2

end SymPlGH.Problem.CSP
