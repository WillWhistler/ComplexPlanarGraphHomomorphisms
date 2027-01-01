module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryNumericQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710ActualResources

/-!
# Identifying the two target symbols with original named CSP symbols

The unary-power printer uses only two target labels. Both are required
to have exact arity-and-table witnesses in the original fixed language.
The derived powers do not occur in this resource statement.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]

/-- The original fixed language contains the ordered ternary `f` and
one actual projective unary `[s,sω]`. -/
def CaiFuCor76OneUnaryNamedResources
    (language : WeightedLanguage K 2)
    (table : (Fin 3 → Fin 2) → K)
    (scalar ω : K) : Prop :=
  CaiFuSignatureInLanguage language table ∧
    CaiFuSignatureInLanguage language
      (fun bits : Fin 1 → Fin 2 =>
        scalar * (if bits 0 = 0 then 1 else ω))

/-- Every target symbol printed by the power compiler is literally an
original named symbol of the final fixed language. -/
theorem caiFuCor76OneUnaryNamedResources_cover_target
    (language : WeightedLanguage K 2)
    (table : (Fin 3 → Fin 2) → K)
    (scalar ω : K)
    (hresources : CaiFuCor76OneUnaryNamedResources
      language table scalar ω) :
    ∀ targetLabel : Fin
      (caiFuCor76NamedPowerTargetLanguage
        table scalar ω).signatureCount,
      ∃ sourceLabel : Fin language.signatureCount,
        ∃ h : language.arity sourceLabel =
            (caiFuCor76NamedPowerTargetLanguage
              table scalar ω).arity targetLabel,
          ∀ bits : Fin
            ((caiFuCor76NamedPowerTargetLanguage
              table scalar ω).arity targetLabel) → Fin 2,
            language.signature sourceLabel
              (fun port => bits (Fin.cast h port)) =
              (caiFuCor76NamedPowerTargetLanguage
                table scalar ω).signature targetLabel bits := by
  intro targetLabel
  rcases hresources with ⟨hternary, hunary⟩
  fin_cases targetLabel
  · obtain ⟨label, harity, htable⟩ := hternary
    exact ⟨label, harity, by
      intro bits
      exact htable bits⟩
  · obtain ⟨label, harity, htable⟩ := hunary
    exact ⟨label, harity, by
      intro bits
      exact htable bits⟩

end SymPlGH.Bridge
