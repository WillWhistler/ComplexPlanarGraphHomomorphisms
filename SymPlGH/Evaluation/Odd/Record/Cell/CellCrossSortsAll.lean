module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsJCutJ
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCrossSorts
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCrossLt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairLiftOld
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableGradeK

/-!
# The comparison at independent positions at the codes of the cell at the sorts (Section 15)

See Section 15.

* `cross_at_pair`: the comparison at a pair `d` at the conjugation by the slot exchange of the pair of the cell with
  `d` (the form of `sortsHostAt`, `sortsCodeAt`, `CrossCompare`) from that at the exchange `cellExch d`;
* `cross_sorts`, `crossCompare_sorts`: **the comparison at every code of the cell at the sorts**, with the comparison
  codes on the cut range, from the host comparisons of the grade code and of the centre (`cross_self`, `cross_jCut`).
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
local notation "ASd" d:max => Y.O.res.α (pairSwap Y (cellPair₀ Y) d)

set_option hygiene false in
local notation "LTc" c:max x:max d:max => splitAdj (pairsRead (Fine.wordTy (YB)) (copyBase Y) (copyTransport Y)
  (copyAppendEquiv Y) (copyStrandPassF Y x (cellWordAtPair Y.M Y.O d (c).U))) (copyBaseEquiv Y d (c).U)
  (liftBaseEquiv Y x)

/-- The exchange of the cell at a position pair is the pair swap. -/
theorem cellExch_eq_pairSwap (d : PositionPair S.outer Y.O) : cellExch Y d = pairSwap Y (cellPair₀ Y) d :=
  SymPlGH.Evaluation.Odd.Record.RNatCell.cellExch_eq_pairSwap' Y d

set_option maxHeartbeats 1600000 in
/-- **The comparison at a pair at the slot exchange of the pair of the cell with it**, from that at `cellExch d`. -/
theorem cross_at_pair (x : Bool) (d : PositionPair S.outer Y.O) (c : Y.CellSortCode)
    (h : GAc (AXd d) c x * AAc (AXd d) c x * TDc c x d = KXc c x d * AAc (AXd d) c x * TDc c x d) :
    GAc (ASd d) c x * AAc (ASd d) c x * TDc c x d = LTc c x d * AAc (ASd d) c x * TDc c x d := by
  have h2 := (congrArg (fun a => GAc (Y.O.res.α a) c x * AAc (Y.O.res.α a) c x * TDc c x d =
      KXc c x d * AAc (Y.O.res.α a) c x * TDc c x d) (Y.cellExch_eq_pairSwap d)).mp h
  kernel_exact h2

variable (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
  (comp : Fin 2 → CellSortCode Y)

set_option hygiene false in
/-- The codes of the cell at the sorts. -/
local notation "SCz" => kapp% (Y.cellSorts) Hg Hz comp

set_option hygiene false in
/-- The code of the centre at its sort. -/
local notation "CSz" => kapp% (Y.centreSortCode) Hz

set_option hygiene false in
/-- The lift data of the code of the centre. -/
local notation "CLz" => kapp% (Y.centreLiftData) Hz

set_option maxHeartbeats 1600000 in
/-- **The comparison at every code of the cell at the sorts** (Lemma 15.17): with the comparison codes on the cut range,
from the host comparisons of the grade code and of the centre. -/
theorem cross_sorts (Dm : (ExtCY).Q.obj ⊗ (ExtCY).P.obj ⟶ (ExtCY).Q.obj ⊗ (ExtCY).P.obj)
    (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (hE : Y.JCutWireNat Dm) (hJ : comp = fun _ => Y.jCutSortCodeOld Dm n h hs hE)
    (hg : Y.CellHostCable (Y.gradeSortCode Hg) (Y.gradeLiftData Hg))
    (hz : Y.CellHostCable (CSz) (CLz)) (x : Bool) (t : RNatSort)
    (d : PositionPair S.outer Y.O) :
    sortsHostAt Y (SCz) x t d * sortsCodeAt Y (SCz) x t d *
        TDc ((SCz) t) x d =
      LTc ((SCz) t) x d * sortsCodeAt Y (SCz) x t d *
        TDc ((SCz) t) x d := by
  subst hJ
  cases t with
  | grade => exact Y.cross_at_pair x d _ (Y.cross_self x d (Y.gradeLiftData Hg) hg)
  | centre => exact Y.cross_at_pair x d _ (Y.cross_self x d (CLz) hz)
  | comp j =>
    kernel_exact Y.cross_at_pair x d (Y.jCutSortCodeOld Dm n h hs hE) (Y.cross_jCut x d Hg Dm n h hs hE hg)

set_option maxHeartbeats 1600000 in
/-- **The comparison at independent positions at the codes of the cell at the sorts** (Section 15), in
the form of `crossInputs_of_compare`, at every choice of the codes at their left letters. -/
theorem crossCompare_sorts (Dm : (ExtCY).Q.obj ⊗ (ExtCY).P.obj ⟶ (ExtCY).Q.obj ⊗ (ExtCY).P.obj)
    (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (hE : Y.JCutWireNat Dm) (hJ : comp = fun _ => Y.jCutSortCodeOld Dm n h hs hE)
    (hg : Y.CellHostCable (Y.gradeSortCode Hg) (Y.gradeLiftData Hg))
    (hz : Y.CellHostCable (CSz) (CLz)) (Lc : RNatSort → LeftOpenedCode S)
    (L : CrossLaws (cellCodes Y Lc)) (x : Bool) :
    CrossCompare Y (openedNewCodes (cellCodes Y Lc) L)
      (fun t : (openedNewCodes (cellCodes Y Lc) L).τ => ((SCz) t).U) x
      (fun t d => sortsHostAt Y (SCz) x t d)
      (fun t d => sortsCodeAt Y (SCz) x t d) :=
  ⟨fun t d => Y.cross_sorts Hg Hz comp Dm n h hs hE hJ hg hz x t d⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
