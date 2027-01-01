module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandCopies
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiteralNorm
public import SymPlGH.Evaluation.Odd.Record.R.RNatCell
public import SymPlGH.Evaluation.Odd.Fine.CutCornerCountRight
public import SymPlGH.Evaluation.Odd.Structure.BlockCutClosureAt
public import SymPlGH.Decision.Spaces.Pair.UnitAction
public import SymPlGH.Core.ScalarCompComm
public import SymPlGH.Decision.Loops.Cut.Ranges
public import SymPlGH.Evaluation.Odd.Structure.LiteralCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Selection.SuperComparison
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The number of block units of the matching cut on the strand is the block count of a component (Lemma 15.17)

Lemma 15.17 (the graded-simple blocks `B_i`, `i` in a finite set `I`, of the vacuum `B = C_0` all have one
dimension `d_B`, the number of vectors of the algebra `B_i`).

* `CentralBlocks.sum_finrank_centralPart`: the parts `p_a C_0` of the block units have dimensions summing to
  `s |ι| = dim C_0`;
* `CentralBlocks.card_mul_r_mul_dim`: **if every part `p_a C_0` has dimension `d`, then `|G| r d = dim C`**;
* `RNatCell.cellStrand_blockCount`: on the strand of the cell, for block units of the matching cut whose parts
  `p_a C_0` all have the block dimension `d_B` of the host, with `|G| σ |X| = |S| |T|` and `|G| = s_T s_F`, the number
  of block units is the block count `r_j` of every nonzero component `o_j` of the identity of the cell, from
  `|S| |T| = d_B r_j s_T s_F` (`cellVacSupport_mul_eq`);
* `RNatCell.cellStrand_copies_at`: hence the copies at the copied pin of `cellStrand_copies` indexed by the blocks of
  the component, with `|S_o| n = s_T s_F` at the vacuum scales of the cell.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix

namespace CentralBlocks

variable {A : MatchingCutAlgebra} (Z : CentralBlocks A)

end CentralBlocks

end SymPlGH.Evaluation.Odd.Selection

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Evaluation.Odd.Selection SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.CentresOneY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
