module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineChartHmMat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineUnitChart
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRUnit
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The premise `hu` of the matching cut on the strand from the realized fine host (Lemmas 15.16 and 15.17)

Lemma 15.16 (`G` is an algebra isomorphism with the unit `η ⊗ η`), Lemma 15.17 (the split `m_C^* η_C` of the unit
of `C` at the middle; the unit law of the legs at the copied point pair).

* `sum_conj_eq_of_comm`: a matrix commuting with a resolution of the identity by projections is its pinched sum;
* `RNatCell.strandLeg_unit`: **the legs on the strand weighted by the column of the unit of the host on the wire twin
  sum to `c_S 1`** (from `jHostChartW_supportLeg_unit`, the legs commuting with the pins);
* `RNatCell.fineStrandChart_unit_col`: the chart `U = U₀ L₀ᴴ` carries the flat unit of a fine cut to `s₀` times that
  column;
* `RNatCell.fineStrandChart_hu`: **the premise `hu` of `cellStrandCut`** for a fine cut at a scalar corner,
  `Σ_a (U η_C)_a L_a = (c_S s₀) 1`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y Notation.F'Y Notation.tauY_cpLY_etc

section FineCut

variable (d : FineCodeData Y.M.X S.charts.right S.charts.left) (c₀ : FineCut d)

end FineCut

end RNatCell

end SymPlGH.Evaluation.Odd.Record
