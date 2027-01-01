module

public import SymPlGH.Bridge.Gaussian.GaussianWireModeTokenProgram
public import SymPlGH.Complexity.Structured.NaturalListSum
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Core.PortOrder

/-!
# Costed prefix offsets in the physical Fock mode order

For a fixed Fock presentation, a numeric edge-sort row is mapped to
its mode-count row. The offset before edge `e` is the exact sum of the
first `e` mode counts. The program uses a framed prefix cut and the
standard binary-natural list-sum TM2, so its running time is paid by
the physically present edge-sort frames.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Core.Gaussian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} {Γ : Grading d}

/-- The fixed mode count of one numeric sort tag, with zero on an
out-of-range tag. -/
noncomputable def numericSortModeCountProgram
    (B : CommonFockBases Γ) :
    Program ℕ ℕ natBitEncoding natBitEncoding :=
  (lengthFramedList unitBitEncoding).comp
    (numericSortModeTokensProgram B)

/-- The mode count program counts the mode tokens of a sort. -/
@[simp] theorem numericSortModeCountProgram_run
    (B : CommonFockBases Γ) (sort : ℕ) :
    (numericSortModeCountProgram B).run sort =
      ((numericSortModeTokensProgram B).run sort).length := rfl

/-- Compute every mode count in an edge-major numeric sort row. -/
noncomputable def numericModeCountRowProgram
    (B : CommonFockBases Γ) :
    Program (List ℕ) (List ℕ)
      (listBitEncoding natBitEncoding)
      (listBitEncoding natBitEncoding) :=
  mapFramedList (numericSortModeCountProgram B)

/-- The mode count row program counts the modes of each sort. -/
@[simp] theorem numericModeCountRowProgram_run
    (B : CommonFockBases Γ) (sorts : List ℕ) :
    (numericModeCountRowProgram B).run sorts =
      sorts.map (numericSortModeCountProgram B).run := rfl

/-- Sum the first `edge` fixed sort mode counts, using a physical
prefix cut and a bounded binary-natural fold. -/
noncomputable def numericWireModeOffsetProgram
    (B : CommonFockBases Γ) :
    Program (ℕ × List ℕ) ℕ
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding))
      natBitEncoding := by
  let index := projectFirst natBitEncoding
    (listBitEncoding natBitEncoding)
  let sorts := projectSecond natBitEncoding
    (listBitEncoding natBitEncoding)
  let counts := (numericModeCountRowProgram B).comp sorts
  let cut := (takeFramedList natBitEncoding).comp
    (index.fanout counts)
  exact naturalListSum.comp cut

/-- The wire mode offset program sums the mode counts of the earlier wires. -/
@[simp] theorem numericWireModeOffsetProgram_run
    (B : CommonFockBases Γ)
    (edge : ℕ) (sorts : List ℕ) :
    (numericWireModeOffsetProgram B).run (edge, sorts) =
      (((numericModeCountRowProgram B).run sorts).take edge).sum := rfl

end SymPlGH.Bridge.Gaussian
