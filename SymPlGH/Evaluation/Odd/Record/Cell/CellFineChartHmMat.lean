module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineChartHm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineMulRead
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Structure.CellLabelTransfer
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLeftAct
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The premise `hm` of the matching cut on the strand from the realized fine host (Lemmas 15.16 and 15.17)

Lemma 15.16 (`Θ := G^*`; `G` is an algebra isomorphism from the fine host onto `Z`),
Lemma 15.17 (the chart of the matching cut on the strand).

At the cell, with `U₀` the reading at the copied point pair `t₀` of the realized fine host `F ι_X` on the wire twin
(`fineChartRd`) and `μ₀ = openedMul copyᴴ τ copyᴴ` the product of the fine host on its labels:

* `fineChart_hm₀`: `μ (U₀ ⊗ U₀) = c_S (U₀ μ₀)`, `μ` the product of the wire twin read at `t₀` (`jHostMulRd`), from the
  product law of the realized fine host (`fineChart_hm_entry`) and the reading of the fine product
  (`cellRead_fineMulW`);
* `fineChart_hm`: **the premise `hm` of the matching cut on the strand** for a fine cut `c₀` of the fine palette of the
  cell at a scalar corner (`hcard`: its flat host has as many coordinates as the labels): with `L₀` the opening of the
  labels at `c₀` and `s₀` its scale, `U = U₀ L₀ᴴ` satisfies `μ (U ⊗ U) = (c_S s₀) (U m)`, `m` the flat host product.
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

/-- **The reading of the realized fine host at the copied point pair**: `U₀(a | p)`. -/
def fineChartRd : Matrix (Fine.wordTy (YB) ((CBaseY) XW)) (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) ℂ :=
  fun a p => (CRc) (F'Y) (T0Y, a) (T0Y, p)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
