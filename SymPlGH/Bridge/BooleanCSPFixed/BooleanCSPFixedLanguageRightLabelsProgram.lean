module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRightResource
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalTemporaryNumericCorrect
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Right-label frames from a fixed Boolean CSP language

The fixed language-to-palette table is part of the machine. The only
variable-length input is the numeric CSP code. Every constraint label is
looked up from its physical occurrence; the marker label is fixed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K]
    (language : WeightedLanguage K 2)
    (palette : Palette K 2)
    (resource : BooleanCSPFixedLanguageRightResource language palette)

abbrev N_booleanCSPFixedLanguageRightLabelsProgram := natBitEncoding
abbrev BooleanCSPFixedLanguageRightLabelsProgram.NL := listBitEncoding N_booleanCSPFixedLanguageRightLabelsProgram
open BooleanCSPFixedLanguageRightLabelsProgram
abbrev BooleanCSPFixedLanguageRightLabelsProgram.LabelsBits := prodBitEncoding NL N_booleanCSPFixedLanguageRightLabelsProgram

/-- The fixed numeric lookup table contains one target-palette label per
language symbol. -/
def BooleanCSPFixedLanguageRightResource.labelTable : List ℕ :=
  List.ofFn fun label : Fin language.signatureCount =>
    (resource.constraintLabel label).val

/-- Total label lookup uses zero on an invalid source label. Checked CSP
instances never enter that fallback branch. -/
noncomputable def booleanFixedLanguageLabelLookupProgram :
    Program ℕ ℕ N_booleanCSPFixedLanguageRightLabelsProgram N_booleanCSPFixedLanguageRightLabelsProgram :=
  (selectFramedListGetD N_booleanCSPFixedLanguageRightLabelsProgram 0).comp
    ((Program.identity N_booleanCSPFixedLanguageRightLabelsProgram).fanout
      (constant N_booleanCSPFixedLanguageRightLabelsProgram NL (resource.labelTable language palette)))

/-- The label lookup program reads the palette label of a language label. -/
@[simp] theorem booleanFixedLanguageLabelLookupProgram_run
    (label : ℕ) :
    (booleanFixedLanguageLabelLookupProgram language palette resource).run label =
      (resource.labelTable language palette)[label]?.getD 0 := rfl

/-- The label table at a language label is its palette constraint label. -/
theorem BooleanCSPFixedLanguageRightResource.labelTable_getD
    (label : Fin language.signatureCount) :
    (resource.labelTable language palette)[label.val]?.getD 0 =
      (resource.constraintLabel label).val := by
  rw [List.getElem?_eq_getElem (by
    simp [BooleanCSPFixedLanguageRightResource.labelTable, label.isLt])]
  simp [BooleanCSPFixedLanguageRightResource.labelTable]

/-- Print constraint and marker target labels from the numeric CSP code.
The lookup table and marker label are constants of the fixed language and
palette resource. -/
noncomputable def booleanFixedLanguageRightLabelsProgram :
    Program RawInstance PhysicalTemporaryRightLabels
      RawInstance.complexityBitEncoding LabelsBits := by
  let constraintLabels : Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding NL :=
    ((mapFramedList
      ((booleanFixedLanguageLabelLookupProgram language palette resource).comp
        RawConstraint.labelProgram)).comp
      RawInstance.constraintsFrameProgram)
  let markerLabel : Program RawInstance ℕ
      RawInstance.complexityBitEncoding N_booleanCSPFixedLanguageRightLabelsProgram :=
    constant RawInstance.complexityBitEncoding N_booleanCSPFixedLanguageRightLabelsProgram resource.markerLabel.val
  exact constraintLabels.fanout markerLabel

/-- The right labels program lists the palette label of each constraint. -/
@[simp] theorem booleanFixedLanguageRightLabelsProgram_run
    (code : RawInstance) :
    (booleanFixedLanguageRightLabelsProgram language palette resource).run code =
      (code.constraints.map fun item =>
        (resource.labelTable language palette)[item.label]?.getD 0,
        resource.markerLabel.val) := by
  simp [booleanFixedLanguageRightLabelsProgram]

/-- With canonical constraint numbering, the costed label printer is
exactly the `BooleanCSPFixedRightResource` labels supplied by the fixed
language table. -/
theorem booleanFixedLanguageRightLabelsProgram_rowMajor
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell)) :
    (booleanFixedLanguageRightLabelsProgram language palette resource).run code =
      ((resource.ofCheckedCode language palette code hwell).physicalTemporaryLabels
        (code.denoteWeighted language hwell)
        (rawInstanceRowMajorNumbering language code hwell numbering)
        palette) := by
  rw [booleanFixedLanguageRightLabelsProgram_run]
  let problem := code.denoteWeighted language hwell
  change
    (code.constraints.map (fun item =>
        (resource.labelTable language palette)[item.label]?.getD 0),
      resource.markerLabel.val) =
    (List.ofFn (fun row : Fin (Fintype.card problem.Constraint) =>
        (resource.constraintLabel
          (code.labelAt hwell
            ((rawInstanceRowMajorNumbering language code hwell numbering).constraintIndex.symm
              row))).val),
      resource.markerLabel.val)
  congr 1
  rw [code.constraints_eq_ofFn_constraintAt, List.map_ofFn]
  have hcard : code.constraints.length = Fintype.card problem.Constraint := by
    simp [problem, RawInstance.denoteWeighted]
  conv_lhs => rw [List.ofFn_congr hcard]
  congr 1
  funext row
  have hindex :
      (rawInstanceRowMajorNumbering language code hwell numbering).constraintIndex.symm
          row = Fin.cast hcard.symm row := by
    apply Fin.ext
    rfl
  rw [hindex]
  have hlabel := resource.labelTable_getD language palette
    (code.labelAt hwell (Fin.cast hcard.symm row))
  simpa [RawInstance.labelAt] using hlabel

end SymPlGH.Bridge
