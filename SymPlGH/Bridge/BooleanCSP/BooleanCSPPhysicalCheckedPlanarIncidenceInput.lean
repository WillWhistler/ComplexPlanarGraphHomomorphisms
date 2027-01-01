module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalNumericRotationCheckerCorrect
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIncidencePlanarInput

/-!
# Planar incidence input from checked physical rotations

A checked numeric CSP and accepted cyclic variable rows determine the
entire occurrence-incidence rotation map. Planarity is an explicit erased
predicate of that map. No separately supplied semantic numbering or
embedding object is needed to construct the planar incidence input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Source

noncomputable def physicalRawAcceptedNumbering
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, rows) = true) :
    BooleanCSPIncidenceCodeOrder (code.denoteWeighted language hwell) :=
  physicalRawVariableRotationNumbering language code hwell rows
    ((physicalRawRotationValidityProgram_eq_true_iff_valid
      language code hwell rows).mp haccepted)

/-- The map whose variable rotations are the supplied physical rows and
whose constraint rotations are the row-major source scopes. -/
noncomputable def physicalRawAcceptedIncidenceMap
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, rows) = true) : MapCode :=
  let problem := code.denoteWeighted language hwell
  let numbering := physicalRawAcceptedNumbering
    language code hwell rows haccepted
  toMapCode (numbering.rawCode problem)
    (canonicalRotation (numbering.rawCode problem)
      (numbering.leftIncidence problem)
      (numbering.rightIncidence problem))

/-- The accepted physical map uses the reconstructed occurrence numbering
and its canonical ordered-port rotation. -/
theorem physicalRawAcceptedIncidenceMap_eq_numbering
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, rows) = true) :
    let numbered := physicalRawVariableRotationNumbering language code hwell rows
      ((physicalRawRotationValidityProgram_eq_true_iff_valid
        language code hwell rows).mp haccepted)
    physicalRawAcceptedIncidenceMap language code hwell rows haccepted =
      toMapCode (numbered.rawCode (code.denoteWeighted language hwell))
        (canonicalRotation
          (numbered.rawCode (code.denoteWeighted language hwell))
          (numbered.leftIncidence (code.denoteWeighted language hwell))
          (numbered.rightIncidence (code.denoteWeighted language hwell))) := by
  rfl

/-- The erased planarity proof on the induced physical map packages the
semantic planar incidence input. The numbering itself is reconstructed
from the accepted source-paid rotation checker. -/
noncomputable def physicalRawAcceptedPlanarIncidenceInput
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, rows) = true)
    (hplane : (physicalRawAcceptedIncidenceMap
      language code hwell rows haccepted).IsPlanar) :
    BooleanCSPPlanarIncidenceInput
      (code.denoteWeighted language hwell) :=
  ⟨physicalRawAcceptedNumbering language code hwell rows haccepted,
    hplane⟩

end SymPlGH.Bridge
