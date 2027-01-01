module

public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyOldRword
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedWireRange
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The old cable through a word as the old cable through a word with a larger range (Section 15)

See Section 15.

* `copyStrandPassF_rangeIn`, `copyOld_rangeIn`: **for words `w`, `w'` with the same realization word and the range of
  `w` in that of `w'`, the passage of the strand of the vacuum lift `x` through `w`, and its old cable, are those
  through `w'` compressed by the comparisons** (`word_map_of_rangeIn`, `copyOld_sandwich`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.EDagY_cellCopy

/-- **The passage of the strand of the vacuum lift `x` of the cell through a word `w` is its passage through a word
`w'` with the same realization word and a larger range, compressed by the comparisons** (Section 15). -/
theorem copyStrandPassF_rangeIn (x : Bool) (w w' : Detectors.Alpha.AWords (FObjY))
    (h : (FAlphY).rword w = (FAlphY).rword w') (hl : (FAlphY).RangeIn w w' h) :
    copyStrandPassF Y x w = (copyLiftLetter Y x ◁ rwordCmp Y w w' h) ≫ copyStrandPassF Y x w' ≫
      (rwordCmp Y w' w h.symm ▷ copyLiftLetter Y x) := by
  apply InducedCategory.hom_ext
  exact Detectors.Alpha.Realized.word_map_of_rangeIn (FAlphY) _ w w' h hl

/-- **The old cable of a strand through a word `w` is the old cable through a word `w'` with the same
realization word and a larger range, compressed by the transports of the comparisons** (Section 15). -/
theorem strandCopyOld_rangeIn (Z : Detectors.Alpha.AWords (FObjY)) (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w')
    (hl : (FAlphY).RangeIn w w' h)
    (hp : p w = (Z ◁ rwordCmp Y w w' h) ≫ p w' ≫
      (rwordCmp Y w' w h.symm ▷ Z)) :
    strandCopyOld Y Z p w = ((FCTY) (rwordCmp Y w' w h.symm) ⊗ₖ (1 : Matrix FYw[Z] FYw[Z] ℂ)) *
      strandCopyOld Y Z p w' * ((1 : Matrix FYw[Z] FYw[Z] ℂ) ⊗ₖ (FCTY) (rwordCmp Y w w' h)) := by
  have a := hp
  exact strandCopyOld_sandwich Y Z p (rwordCmp Y w w' h) (rwordCmp Y w' w h.symm) a

/-- **The old cable of the vacuum lift `x` through a word `w` is the old cable through a word `w'` with the same
realization word and a larger range, compressed by the transports of the comparisons** (Section 15). -/
theorem copyOld_rangeIn (x : Bool) (w w' : Detectors.Alpha.AWords (FObjY)) (h : (FAlphY).rword w = (FAlphY).rword w')
    (hl : (FAlphY).RangeIn w w' h) :
    copyOld Y x w = ((FCTY) (rwordCmp Y w' w h.symm) ⊗ₖ (1 : Matrix FYw[FXl[x]] FYw[FXl[x]] ℂ)) *
      copyOld Y x w' * ((1 : Matrix FYw[FXl[x]] FYw[FXl[x]] ℂ) ⊗ₖ (FCTY) (rwordCmp Y w w' h)) :=
  by kernel_exact strandCopyOld_rangeIn (Z := copyLiftLetter Y x) (p := copyStrandPassF Y x) (w := w) (w' := w') (h := h) (hl := hl) (hp := copyStrandPassF_rangeIn Y x w w' h hl) ..

end RNatCell

end SymPlGH.Evaluation.Odd.Record
