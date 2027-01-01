module

public import SymPlGH.Complexity.Structured.FramedListFlatten
public import Mathlib.Logic.Equiv.Fin.Basic
public import SymPlGH.Core.GaussianFiniteSigmaWord
public import SymPlGH.Core.GradedSpliceMatrix
public import SymPlGH.Core.SubdivisionNumericProgram
public import SymPlGH.Core.PortOrder

/-!
# Costed source-ordered darts for mixed native networks

The mixed source skeleton records a label and an ordered port list for
each vertex. A fixed finite palette supplies the corresponding
variance profile. This standard-TM2 writer reconstructs the complete
signed dart word, with an explicit default on malformed labels and
short rows. For a marked binary operator the extra profile is always
`[false, true]`, independent of its variable tensor table.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity.Structured

variable {d : ℕ} {Γ : Grading d} {K : Type} [Field K]

abbrev NativeMixedNumericDartProgram.N := natBitEncoding
open NativeMixedNumericDartProgram
abbrev NativeMixedNumericDartProgram.B := boolBitEncoding
abbrev NativeMixedNumericDartProgram.LN := listBitEncoding N
abbrev NativeMixedNumericDartProgram.LB := listBitEncoding B
abbrev NativeMixedNumericDartProgram.NB := prodBitEncoding N B
abbrev NativeMixedNumericDartProgram.LNB := listBitEncoding NB
abbrev NativeMixedNumericDartProgram.R := numericRowBitEncoding

/-- Reconstruct the variance tags in one proof-free mixed row. -/
def numericMixedDartRow (profiles : List (List Bool))
    (row : NumericRow) : List (ℕ × Bool) :=
  row.2.mapIdx fun index edge =>
    (edge, (profiles[row.1]?.getD []).getD index false)

/-- A fixed finite variance table is looked up at polynomial bit
cost; malformed labels receive an empty profile. -/
noncomputable def numericMixedVarianceProfileProgram
    (profiles : List (List Bool)) :
    Program ℕ (List Bool) N LB :=
  (selectFramedListGetD LB []).comp
    ((Program.identity N).fanout
      (constant N (listBitEncoding LB) profiles))

/-- The variance profile program reads the profile of a label. -/
@[simp] theorem numericMixedVarianceProfileProgram_run
    (profiles : List (List Bool)) (label : ℕ) :
    (numericMixedVarianceProfileProgram profiles).run label =
      profiles[label]?.getD [] := rfl

/-- Reconstruct all signed darts in one row without inspecting the
tensor table carried by its palette label. -/
noncomputable def numericMixedDartRowProgram
    (profiles : List (List Bool)) :
    Program NumericRow (List (ℕ × Bool)) R LNB := by
  let label := projectFirst N LN
  let ports := projectSecond N LN
  let profile := (numericMixedVarianceProfileProgram profiles).comp label
  exact (zipFramedListsWithDefault N B false).comp
    (ports.fanout profile)

/-- `numericMixedDartRowProgram` computes `numericMixedDartRow`. -/
@[simp] theorem numericMixedDartRowProgram_run
    (profiles : List (List Bool)) (row : NumericRow) :
    (numericMixedDartRowProgram profiles).run row =
      numericMixedDartRow profiles row := by
  rcases row with ⟨label, ports⟩
  simp [numericMixedDartRowProgram, numericMixedDartRow]

end SymPlGH.Statement
