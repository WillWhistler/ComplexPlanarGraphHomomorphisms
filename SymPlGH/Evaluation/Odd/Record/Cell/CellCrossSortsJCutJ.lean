module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsJCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The comparison at independent positions for the comparison code on the cut range (Lemma 15.17)

See Lemma 15.17.

* `cross_jCut`: **the comparison for the comparison code on the cut range from the host comparison of the grade
  code** (`cross_carry`).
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
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc

variable {c c' : Y.CellSortCode}

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc Notation.FullCY Notation.HFc Notation.LtSc Notation.AXd
  Notation.GAc Notation.HAc Notation.AAc Notation.AQc Notation.CBc Notation.TDc Notation.KXc

set_option hygiene false in
local notation "JC" => Y.jCutSortCodeOld Dm n h hs hE

set_option maxHeartbeats 1600000 in
/-- **The comparison for the comparison code on the cut range from the host comparison of the grade code**
(Lemma 15.17): the code is carried from the grade code along the realization of the
inverse middle crossing (`jCutLiftData_Q`, `jCutLiftData_U`, `gradeLiftData_Q_jCutW`, `jCutW_act`, `jCutW_nat`). -/
theorem cross_jCut (x : Bool) (d : PositionPair S.outer Y.O)
    (Hd : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Dm : (ExtCY).Q.obj ⊗ (ExtCY).P.obj ⟶ (ExtCY).Q.obj ⊗ (ExtCY).P.obj) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (hE : Y.JCutWireNat Dm) (hP : Y.CellHostCable (Y.gradeSortCode Hd) (Y.gradeLiftData Hd)) :
    GAc (AXd d) (JC) x * AAc (AXd d) (JC) x * TDc (JC) x d = KXc (JC) x d * AAc (AXd d) (JC) x * TDc (JC) x d :=
  Y.cross_carry x d (Y.gradeLiftData Hd) (Y.jCutLiftData Dm n h hs hE) (Y.jCutW Hd Dm n h hs hE)
    (Y.jCutWa Hd Dm n h hs hE) (Y.jCutLiftData_Q Hd Dm n h hs hE) (Y.gradeLiftData_Q_jCutW Hd Dm n h hs hE)
    (Y.jCutLiftData_U Hd Dm n h hs hE _)
    (fun ψ s f => Y.jCutW_nat Hd Dm n h hs hE (cellExch Y d) ψ s f (.inl x)) (Y.jCutW_act Hd Dm n h hs hE) hP

end RNatCell

end SymPlGH.Evaluation.Odd.Record
