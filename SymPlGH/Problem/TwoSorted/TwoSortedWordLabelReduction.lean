module

public import SymPlGH.Problem.TwoSorted.TwoSortedWordLabelWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductOneTable

/-!
# Costed compression of a legal marked graph

A word program that preserves the total grade and product table
gives a parsimonious query to the singleton language. The finite
graded product families also give such programs for the enlarged
product palette of any fixed root-or-zero marks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

abbrev TwoSortedWordLabelReduction.VBits (P : Presentation l r) := valueBitEncoding P.field.toValueCodecPresentation
open TwoSortedWordLabelReduction

set_option backward.isDefEq.respectTransparency false in
/-- The root-or-zero product fold pays variable-length words by the
finite singleton-table product palette. -/
def residueToProductOneTableFiniteQuery (P : Presentation l r)
    (R : ResiduePalette P) (H : ProductRootResources P) :
    StructuredFiniteQuery (residueInputBits R) (singleResidueBits (productOneTableResiduePalette P R H))
      (VBits P) (VBits P) (residueValue R) (singleResidueValue (productOneTableResiduePalette P R H)) := by
  let Q := productOneTablePresentation P R H
  let S := productOneTableResiduePalette P R H
  let left := gradedProductWordFieldLabelProgram P.leftFields R.leftOrder R.leftPositive
    (fun mark => ⟨R.left_grade mark, R.leftGrade_lt mark⟩) H.leftOrder H.leftPositive H.leftRootOrZero
  let right := gradedProductWordFieldLabelProgram P.rightFields R.rightOrder R.rightPositive
    (fun mark => ⟨R.right_grade mark, R.rightGrade_lt mark⟩) H.rightOrder H.rightPositive H.rightRootOrZero
  let raw := (wordMappedFieldedInputProgram P Q left right).restrictInput (predicate := R.Law)
  have exactRaw (input : ResidueInput R) :
      raw.run input = productOneTableFieldedInput P R H input.val := by
    change (wordMappedFieldedInputProgram P Q left right).run input.val = _
    rw [wordMappedFieldedInputProgram_run]
    rfl
  let query := raw.certifyOutput (predicate := S.SingleLaw)
    (fun input => (congrArg S.SingleLaw (exactRaw input)).mpr (productOneTableFieldedInput_singleLaw P R H input))
  have eq (input : ResidueInput R) : query.run input = productOneTableInput P R H input :=
    Subtype.ext (exactRaw input)
  let reduction := ProgramRecovery.ofParsimonious (VBits P) (source := residueValue R)
    (target := singleResidueValue (P := Q) S)
    ⟨query,fun input => (congrArg (singleResidueValue S) (eq input)).trans (productOneTableInput_value P R H input)⟩
  exact reduction.toStructuredFiniteQuery 0

end SymPlGH.TwoSorted
