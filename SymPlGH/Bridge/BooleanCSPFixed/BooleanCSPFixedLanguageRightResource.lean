module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPalette
public import SymPlGH.Problem.CSPEncoding

/-!
# Fixed-language right resources for Boolean CSP incidence queries

A single finite weighted language can choose right-palette labels once per
language symbol. For each checked numeric instance, these choices induce
the problem-dependent `BooleanCSPFixedRightResource` used by the copy
compiler. The fixed copy and marker resources are unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {K : Type} [Field K]
    (language : WeightedLanguage K 2)
    (palette : Palette K 2)

/-- Fixed right-palette realization of every symbol of one weighted
Boolean language, together with the copy and marker resources. -/
structure BooleanCSPFixedLanguageRightResource where
  copy : BooleanFiniteCopyResource palette
  constraintLabel : Fin language.signatureCount → Fin palette.right.length
  constraintArity : ∀ label : Fin language.signatureCount,
    (palette.right.get (constraintLabel label)).arity = language.arity label
  constraintTable : ∀ label : Fin language.signatureCount,
    ∀ states : Fin (language.arity label) → Fin 2,
      (palette.right.get (constraintLabel label)).table
        (fun i => states (Fin.cast (constraintArity label) i)) =
          language.signature label states
  markerLabel : Fin palette.right.length
  markerArity : (palette.right.get markerLabel).arity = 1
  markerTable : ∀ states : Fin 1 → Fin 2,
    (palette.right.get markerLabel).table
      (fun i => states (Fin.cast markerArity i)) = 1

/-- The fixed symbol table supplies the right resource for every checked
instance of the language, without choosing new palette labels per code. -/
noncomputable def BooleanCSPFixedLanguageRightResource.ofCheckedCode
    (resource : BooleanCSPFixedLanguageRightResource language palette)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    BooleanCSPFixedRightResource
      (code.denoteWeighted language hwell) palette where
  copy := resource.copy
  constraintLabel c := resource.constraintLabel (code.labelAt hwell c)
  constraintArity c := resource.constraintArity (code.labelAt hwell c)
  constraintTable c states :=
    resource.constraintTable (code.labelAt hwell c) states
  markerLabel := resource.markerLabel
  markerArity := resource.markerArity
  markerTable := resource.markerTable

/-- The resource restricted to a checked code keeps the constraint labels. -/
@[simp] theorem BooleanCSPFixedLanguageRightResource.ofCheckedCode_constraintLabel
    (resource : BooleanCSPFixedLanguageRightResource language palette)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (c : (code.denoteWeighted language hwell).Constraint) :
    (resource.ofCheckedCode language palette code hwell).constraintLabel c =
      resource.constraintLabel (code.labelAt hwell c) := rfl

/-- The resource restricted to a checked code keeps the marker label. -/
@[simp] theorem BooleanCSPFixedLanguageRightResource.ofCheckedCode_markerLabel
    (resource : BooleanCSPFixedLanguageRightResource language palette)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    (resource.ofCheckedCode language palette code hwell).markerLabel =
      resource.markerLabel := rfl

end SymPlGH.Bridge
