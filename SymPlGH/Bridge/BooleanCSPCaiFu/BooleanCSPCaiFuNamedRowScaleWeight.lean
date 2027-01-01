module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedNamedTableLaw

/-!
# Exact weight of a named projective CSP row

One literal right-language row may carry a nonzero projective scalar.
The scalar appears once per occurrence, independently of its ordered
scope or repeated variables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

/-- A one-symbol ordered table with a fixed scalar has a literal
original-language label. -/
def caiFuNamedScaledOneTableEmbedding
    (P : Presentation 2) (arity : ℕ)
    (base : (Fin arity → Fin 2) → P.K)
    (label : Fin P.palette.right.length)
    (harity : (P.palette.right.get label).arity = arity)
    (scalar : P.K)
    (htable : ∀ bits,
      (P.palette.right.get label).table
        (bits ∘ Fin.cast harity) = scalar * base bits) :
    CSPFixedLabelEmbedding
      (caiFuOneTableLanguage
        (fun bits : Fin arity → Fin 2 => scalar * base bits))
      (languageOfList P.palette.right) where
  label := fun _ => label
  arity_eq := by
    intro index
    fin_cases index
    exact harity
  table_eq := by
    intro index bits
    fin_cases index
    exact htable bits

/-- A named right row with table `scalar * base` contributes exactly
that scalar times the ordered base row weight on every assignment. -/
theorem caiFuNamedScaledRow_weightAt
    (P : Presentation 2) (arity : ℕ)
    (base : (Fin arity → Fin 2) → P.K)
    (label : Fin P.palette.right.length)
    (harity : (P.palette.right.get label).arity = arity)
    (scalar : P.K)
    (htable : ∀ bits,
      (P.palette.right.get label).table
        (bits ∘ Fin.cast harity) = scalar * base bits)
    (variableCount : ℕ) (scope : List ℕ)
    (hrow : ({ label := 0, scope := scope } : RawConstraint).WellFormed
      (caiFuOneTableLanguage base).toIndexedArityFamily
      variableCount)
    (assignment : Fin variableCount → Fin 2) :
    ({ label := label.val, scope := scope } : RawConstraint).weightAt
        (languageOfList P.palette.right)
        variableCount assignment =
      scalar * ({ label := 0, scope := scope } : RawConstraint).weightAt
        (caiFuOneTableLanguage base) variableCount assignment := by
  let scaled : (Fin arity → Fin 2) → P.K :=
    fun bits => scalar * base bits
  have hscaled : ({ label := 0, scope := scope } : RawConstraint).WellFormed
      (caiFuOneTableLanguage scaled).toIndexedArityFamily
      variableCount := hrow
  have hnamed := (caiFuNamedScaledOneTableEmbedding P arity base
    label harity scalar htable).mapConstraint_weightAt
      { label := 0, scope := scope } variableCount hscaled assignment
  have hscale :
      ({ label := 0, scope := scope } : RawConstraint).weightAt
        (caiFuOneTableLanguage scaled) variableCount assignment =
      scalar * ({ label := 0, scope := scope } : RawConstraint).weightAt
        (caiFuOneTableLanguage base) variableCount assignment := by
    rw [RawConstraint.weightAt_checked
      (caiFuOneTableLanguage scaled) variableCount
      { label := 0, scope := scope } hscaled assignment,
      RawConstraint.weightAt_checked
        (caiFuOneTableLanguage base) variableCount
        { label := 0, scope := scope } hrow assignment]
    rfl
  calc
    _ = ({ label := 0, scope := scope } : RawConstraint).weightAt
          (caiFuOneTableLanguage scaled) variableCount assignment := by
      simpa [caiFuNamedScaledOneTableEmbedding,
        CSPFixedLabelEmbedding.mapConstraint,
        CSPFixedLabelEmbedding.numericLabel,
        caiFuOneTableLanguage] using hnamed
    _ = _ := hscale

end SymPlGH.Bridge
