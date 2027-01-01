module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyPrintedRealization
public import SymPlGH.Bridge.Gadget.GadgetFamilyLookup

/-!
# Printed fixed-palette family for temporary Boolean copy labels

The selected realization is the actual palette-labelled spider printed
from its incidence degree. The statement keeps the input-dependent
temporary copy labels separate from the three fixed palette resources.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable (P : Presentation 2)
    (problem : WeightedInstance P.K 2)
    (numbering : BooleanCSPIncidenceCodeOrder problem)
    (right : BooleanCSPFixedRightResource problem P.palette)

private theorem transportedRealization_gadget
    (newLeft newRight : List (Statement.Signature P.K 2))
    {arity otherArity : ℕ} {label otherLabel : Bool × ℕ}
    (hlabel : label = otherLabel) (harity : arity = otherArity)
    (actual : AdjoinedGadgetRealization P newLeft newRight
      otherArity otherLabel) :
    ((show AdjoinedGadgetRealization P newLeft newRight arity label =
        AdjoinedGadgetRealization P newLeft newRight
          otherArity otherLabel by rw [hlabel, harity]).symm ▸ actual).gadget =
      actual.gadget := by
  cases hlabel
  cases harity
  rfl

private theorem transportedRealization_scalar
    (newLeft newRight : List (Statement.Signature P.K 2))
    {arity otherArity : ℕ} {label otherLabel : Bool × ℕ}
    (hlabel : label = otherLabel) (harity : arity = otherArity)
    (actual : AdjoinedGadgetRealization P newLeft newRight
      otherArity otherLabel) :
    ((show AdjoinedGadgetRealization P newLeft newRight arity label =
        AdjoinedGadgetRealization P newLeft newRight
          otherArity otherLabel by rw [hlabel, harity]).symm ▸ actual).scalar =
      actual.scalar := by
  cases hlabel
  cases harity
  rfl

/-- Every foreign temporary copy label has a scalar-one printed
fixed-palette realization. -/
noncomputable def BooleanCSPFixedRightResource.copyFamilyPrinted :
    FixedPaletteSubstitution P
      (booleanDirectCopySignatures problem numbering) [] where
  realization := by
    intro arity label hvalid hforeign
    let witness := booleanTemporaryForeignLabel_variable
      problem numbering P.palette arity label hvalid hforeign
    let v := Classical.choose witness
    have hlabel : label =
        (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val) :=
      (Classical.choose_spec witness).1
    have harity : arity = booleanLeftArity problem v :=
      (Classical.choose_spec witness).2
    clear_value v
    let actual := booleanPrintedFixedCopyRealization P problem numbering right.copy
      (booleanDirectCopySignatures problem numbering) [] v
      (booleanTemporaryCopyLabel problem numbering P.palette v).val
      (boolean_temporary_copy_decoder problem numbering P.palette v)
    have htype :
        AdjoinedGadgetRealization P
          (booleanDirectCopySignatures problem numbering) [] arity label =
        AdjoinedGadgetRealization P
          (booleanDirectCopySignatures problem numbering) []
          (booleanLeftArity problem v)
          (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val) := by
      rw [hlabel, harity]
    exact htype.symm ▸ actual

private theorem temporaryCopyLabel_injective
    {first second : problem.Variable}
    (h : (booleanTemporaryCopyLabel problem numbering P.palette first).val =
      (booleanTemporaryCopyLabel problem numbering P.palette second).val) :
    first = second := by
  have hindex : numbering.variableIndex first =
      numbering.variableIndex second := by
    apply Fin.ext
    simpa only [booleanTemporaryCopyLabel, Fin.val_mk] using
      Nat.add_left_cancel h
  exact numbering.variableIndex.injective hindex

/-- The family's semantic selection at a particular temporary label
is exactly the source-paid code for that variable's copy degree. -/
theorem BooleanCSPFixedRightResource.copyFamilyPrinted_gadget
    (v : problem.Variable)
    (hvalid : PaletteLabelValid
      (P.palette.extend (booleanDirectCopySignatures problem numbering) [])
      (booleanLeftArity problem v)
      (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val))
    (hforeign : IsForeignLabel P.palette
      (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val)) :
    ((right.copyFamilyPrinted P problem numbering).realization
      (booleanLeftArity problem v)
      (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val)
      hvalid hforeign).gadget =
        printedCopyPaletteCode P.palette right.copy
          (booleanCopyDegree problem v) := by
  simp only [BooleanCSPFixedRightResource.copyFamilyPrinted]
  let witness := booleanTemporaryForeignLabel_variable
    problem numbering P.palette
    (booleanLeftArity problem v)
    (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val)
    hvalid hforeign
  have hchosen : Classical.choose witness = v := by
    have hlabel := (Classical.choose_spec witness).1
    have hval :
        (booleanTemporaryCopyLabel problem numbering P.palette
          (Classical.choose witness)).val =
        (booleanTemporaryCopyLabel problem numbering P.palette v).val := by
      exact congrArg Prod.snd hlabel.symm
    exact temporaryCopyLabel_injective P problem numbering hval
  let chosen := Classical.choose witness
  have hlabel :
      (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val) =
      (false, (booleanTemporaryCopyLabel problem numbering P.palette chosen).val) :=
    (Classical.choose_spec witness).1
  have harity : booleanLeftArity problem v =
      booleanLeftArity problem chosen :=
    (Classical.choose_spec witness).2
  let actual := booleanPrintedFixedCopyRealization P problem numbering
    right.copy (booleanDirectCopySignatures problem numbering) [] chosen
    (booleanTemporaryCopyLabel problem numbering P.palette chosen).val
    (boolean_temporary_copy_decoder problem numbering P.palette chosen)
  have htype :
      AdjoinedGadgetRealization P
        (booleanDirectCopySignatures problem numbering) []
        (booleanLeftArity problem v)
        (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val) =
      AdjoinedGadgetRealization P
        (booleanDirectCopySignatures problem numbering) []
        (booleanLeftArity problem chosen)
        (false, (booleanTemporaryCopyLabel problem numbering P.palette chosen).val) := by
    rw [hlabel, harity]
  change (htype.symm ▸ actual).gadget = _
  have hcast : (htype.symm ▸ actual).gadget = actual.gadget := by
    exact transportedRealization_gadget P
      (booleanDirectCopySignatures problem numbering) []
      hlabel harity actual
  rw [hcast]
  change (booleanPrintedFixedCopyRealization P problem numbering right.copy
    (booleanDirectCopySignatures problem numbering) [] chosen
    (booleanTemporaryCopyLabel problem numbering P.palette chosen).val
    (boolean_temporary_copy_decoder problem numbering P.palette chosen)).gadget = _
  rw [booleanPrintedFixedCopyRealization_gadget]
  exact congrArg (printedCopyPaletteCode P.palette right.copy ∘
      booleanCopyDegree problem) hchosen

/-- The printed family never introduces a projective scale factor. -/
theorem BooleanCSPFixedRightResource.copyFamilyPrinted_scalar
    (arity : ℕ) (label : Bool × ℕ)
    (hvalid : PaletteLabelValid
      (P.palette.extend (booleanDirectCopySignatures problem numbering) [])
      arity label)
    (hforeign : IsForeignLabel P.palette label) :
    ((right.copyFamilyPrinted P problem numbering).realization
      arity label hvalid hforeign).scalar = 1 := by
  simp only [BooleanCSPFixedRightResource.copyFamilyPrinted]
  let witness := booleanTemporaryForeignLabel_variable
    problem numbering P.palette arity label hvalid hforeign
  let chosen := Classical.choose witness
  have hlabel : label =
      (false, (booleanTemporaryCopyLabel problem numbering
        P.palette chosen).val) := (Classical.choose_spec witness).1
  have harity : arity = booleanLeftArity problem chosen :=
    (Classical.choose_spec witness).2
  let actual := booleanPrintedFixedCopyRealization P problem numbering
    right.copy (booleanDirectCopySignatures problem numbering) [] chosen
    (booleanTemporaryCopyLabel problem numbering P.palette chosen).val
    (boolean_temporary_copy_decoder problem numbering P.palette chosen)
  have htype :
      AdjoinedGadgetRealization P
        (booleanDirectCopySignatures problem numbering) [] arity label =
      AdjoinedGadgetRealization P
        (booleanDirectCopySignatures problem numbering) []
        (booleanLeftArity problem chosen)
        (false, (booleanTemporaryCopyLabel problem numbering
          P.palette chosen).val) := by
    rw [hlabel, harity]
  change (htype.symm ▸ actual).scalar = 1
  rw [transportedRealization_scalar P
    (booleanDirectCopySignatures problem numbering) []
    hlabel harity actual]
  rfl

/-- The finite-table lookup, when instantiated for this particular
source, returns exactly the source-paid palette code and unit scalar.
The table itself is input-dependent, so this theorem does not assert a
uniform source-only lookup machine. -/
theorem BooleanCSPFixedRightResource.copyFamilyPrinted_lookup
    (v : problem.Variable)
    (hvalid : PaletteLabelValid
      (P.palette.extend (booleanDirectCopySignatures problem numbering) [])
      (booleanLeftArity problem v)
      (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val))
    (hforeign : IsForeignLabel P.palette
      (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val)) :
    ((right.copyFamilyPrinted P problem numbering).lookupProgram P
      (booleanDirectCopySignatures problem numbering) []).run
        (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val) =
      some (printedCopyPaletteCode P.palette right.copy
        (booleanCopyDegree problem v), 1) := by
  rw [FixedPaletteSubstitution.lookupProgram_realization P
    (booleanDirectCopySignatures problem numbering) []
    (right.copyFamilyPrinted P problem numbering)
    (booleanLeftArity problem v)
    (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val)
    hvalid hforeign]
  congr 1
  exact Prod.ext
    (right.copyFamilyPrinted_gadget P problem numbering v hvalid hforeign)
    (right.copyFamilyPrinted_scalar P problem numbering
      (booleanLeftArity problem v)
      (false, (booleanTemporaryCopyLabel problem numbering P.palette v).val)
      hvalid hforeign)

end SymPlGH.Bridge
