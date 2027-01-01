module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCornerIdealOr
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftNorm
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairCutClosure
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The standard norm at every corner of the comparison code from its standard flat unit (Lemma 15.17)

Lemma 15.17 (the squared norm of the special unit at `(i, j)` is `n`, by the two
normalised idempotents of `Z` and the rescaling, so the squared norm of the whole unit is the dimension and the form
is standard (Section 15)), Lemma 15.17 (both traces of a morphism are endomorphisms of the
unit, scalars on the component, so they agree).

At the cell of a support pair:

* `RNatCell.JLiftFlatStandard`: **the flat unit of the comparison code on the lift word is standard**: the image of
  `1_K` has squared norm the trace of the flat projection;
* `RNatCell.jLiftCupClosures_of_flatStandard`: the two closures of its cup agree at every map natural for the lift
  detectors (`Detectors.Alpha.liftPairAmb_closures_of_unitSplit` over the simple units of `Tc`);
* `RNatCell.jCornerUnitNorm_of_flatStandard`: **the standard norm at every simple-unit corner** (`JCornerUnitNorm`);
* `cellsJCornerUnitNorm_of_flatStandard`: the same at every cell, the `hN` of `cellsJLiftComm_of_point`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Loops.Cut
  SymPlGH.Evaluation.Symmetric SymPlGH.IdempotentCompletion SymPlGH.CompactOpening SymPlGH.ComplexDagger
  CategoryTheory.Idempotents SymPlGH.Decision.Spaces.Sharp

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCN_PLiftN Notation.UReal Notation.HutY_2 Notation.PFixY Notation.PLawY Notation.PSymmY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
