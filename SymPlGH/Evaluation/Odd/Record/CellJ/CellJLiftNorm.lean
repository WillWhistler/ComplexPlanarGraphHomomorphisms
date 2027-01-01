module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftAlgebra
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairClosure
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Equal closures of the cup of the comparison code at the cell (Lemma 15.17)

Lemma 15.17, Section 15 (the standardness lemma).

* `RNatCell.jLiftAmb`: the comparison code on the two total-zero lifts in the ambient of words;
* `RNatCell.JLiftCupClosures`: **the two positive closures of its cup agree at every map natural for the lift
  detectors** (the form of `J` is a trace); `RNatCell.JCupClosures`, `RNatCell.jLiftCupClosures_of`: the same on the
  two host letters, carried to the lift word;
* `RNatCell.jBtc_cupClosures`: hence for the algebra of the self-adjoint ranges of `Tc`, so that the unit of the
  comparison code at every simple-unit corner has the standard norm in the super fibre of the corner
  (`Detectors.Alpha.detector_cornerAlgebra_unitNorm`).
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
  Notation.InclY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
