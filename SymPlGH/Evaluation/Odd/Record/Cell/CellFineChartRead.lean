module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineHostMulRead
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine host on the wire twin, as a map of words with the projection letters (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 (the reading at the
last two slots).

At the cell (`RNatCell`), the fine host `F(D_R) ⊗ F(D_L)` is the projection letter `FP` (the identity of its base
word). Its product as a map of words is `fineMulW = (j ⊗ j) m_fine j^*`, `j` the inclusion of the range of the letter
(`ReadWords.projJ`). The corner map of the fine host into the probes followed by the realizations of the probes,
`F = G ι` (`fineChartWord`), carries it to the product of the wire twin (`fineChartWord_mul`):
`(F ⊗ F) μ_X = c_S (fineMulW F)`, the map form whose reading at the copied point pair gives the premise `hm` of the
matching cut on the strand.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

variable {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C'] [MonoidalPreadditive C']
  [MonoidalLinear ℂ C']

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY

/-- **The fine product as a map of words on the projection letter of the fine host**: `(j ⊗ j) m_fine j^*`. -/
def fineMulW : ((Word.letter (Sum.inr (FPY)) ⊗ Word.letter (Sum.inr (FPY)) : ReadWords.Words (ReadWords.extRead
    (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite)
    (pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR).toShores.read))) ⟶
    Word.letter (Sum.inr (FPY)) :=
  InducedCategory.homMk ((PJY ⊗ₘ PJY) ≫ FMulY ≫ BimCat.adj (PJY))

/-- **The fine host on the wire twin of the probes**: the corner map followed by the realizations of the probes. -/
abbrev fineChartWord := fineCornerY Y ≫ (inclTF)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
