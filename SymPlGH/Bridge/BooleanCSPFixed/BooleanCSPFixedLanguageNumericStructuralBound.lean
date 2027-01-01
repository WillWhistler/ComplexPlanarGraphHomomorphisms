module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawGuardedStep
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyStructuralSourceBound
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopySourceBitCap

/-!
# Numeric source bound for temporary-copy substitutions

For one fixed weighted Boolean language and one fixed copy resource,
every temporary copy replacement has structural cost linear in the
complete dimension-witnessed numeric CSP word. The bound is independent
of the source instance, its cyclic rotation witness, and its degree.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)

/-- One fixed coefficient bounds the structural cost of every selected
copy spider by the physical numeric source length. -/
theorem rawInstanceCopyFamily_structuralBound_sourceBits
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell)) :
    let problem := code.denoteWeighted language hwell
    let canonical := rawInstanceRowMajorNumbering
      language code hwell numbering
    ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
      P problem canonical).StructuralBound P
        (booleanDirectCopySignatures problem canonical) []
        (printedCopyStructuralSourceCoefficient P resource.copy *
          (RawInstance.complexityBitEncoding.size code + 1)) := by
  dsimp only
  intro arity label hvalid hforeign
  let problem := code.denoteWeighted language hwell
  let canonical := rawInstanceRowMajorNumbering
    language code hwell numbering
  let right := resource.ofCheckedCode language P.palette code hwell
  obtain ⟨v, hlabel, harity⟩ :=
    booleanTemporaryForeignLabel_variable problem canonical
      P.palette arity label hvalid hforeign
  subst label
  subst arity
  rw [right.copyFamilyPrinted_gadget P problem canonical v
    hvalid hforeign]
  have hitem := printedCopySpider_itemCount_le
    P.palette resource.copy (booleanCopyDegree problem v)
  have hdegree := numeric_booleanCopyDegree_le_sourceSize
    language code hwell canonical v
  have hstruct := gadgetStructuralCost_le_two_itemCount
    (printedCopyPaletteCode P.palette resource.copy
      (booleanCopyDegree problem v))
  change gadgetStructuralCost
      (printedCopyPaletteCode P.palette resource.copy
        (booleanCopyDegree problem v)) ≤ _
  have hshape :
      (printedCopyPaletteCode P.palette resource.copy
        (booleanCopyDegree problem v)).shape.itemCount =
      (printedCopySpider P.palette resource.copy
        (booleanCopyDegree problem v)).gadget.itemCount := rfl
  rw [hshape] at hstruct
  dsimp [printedCopyStructuralSourceCoefficient]
  nlinarith

end SymPlGH.Bridge
