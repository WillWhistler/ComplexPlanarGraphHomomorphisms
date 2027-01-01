module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortCableBridge
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsSingleStar
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutConsL
public import SymPlGH.Evaluation.Odd.Fine.LiftNatFrame
public import SymPlGH.Evaluation.Odd.Record.CodeRelHom
public import SymPlGH.Evaluation.Odd.Codes.StepOneRight
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The merged passage of a code of the cell at the sorts through the lift, at the pair of the cell (Lemma 15.17)

Lemma 15.17 (at the pair of the cell the transported lift is the whole lift).

* `RNatCell.sorts_bridgeG`: the passage of a code at the sorts through the vacuum lift agrees on the range of the code
  with the pin cable of the host cable `sortG1` (`sort_cableBridge` on the coordinates of the sorts);
* `RNatCell.sorts_mergedRel_pair`: **the relative passage of the lift through a code at the sorts, merged at the
  pair of the cell, is the transport of `sortG1` after the merged inclusion of the code**
  (`relPass_of_bridge`, `sort_mergeReadG`, `single_star_algebra`);
* `RNatCell.sorts_mergedIncl_natural`: the merged inclusion of the code carries the transport of the identity of the
  lift moved past the word of the code to the transport conjugated by the code crossing the old frame;
* `RNatCell.sorts_liftNat₀_pair`: **`LiftNat₀` at the pair of the cell**, given that the transported host cable
  carries the transport beside the lift to its left tensor rule on the merged range of the code (`hTM`).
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
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY


variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (L : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))

open scoped Notation.BXY Notation.IS

set_option hygiene false in
local notation "QT[" t "]" => (show Matrix (BXY × IS[t]) (IS[t] × BXY) ℂ from cellOwnPass Y (fun t => (sc t).K)
  (fun t => (sc t).Pw) hper (fun t => (sc t).Hd) L (cellLiftLetter Y x) t)

open scoped Notation.QS_EmS_etc Notation.WuS Notation.ΨS

open scoped Notation.LtS

set_option hygiene false in
local notation "CuS[" t "]" => S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (sc t).U)) Y.O.sort Y.O.res.ι

set_option hygiene false in
local notation "PiS[" t "]" => S.outer.compPass ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).newCodeCarrier
  t) Y.O.sort Y.O.res.ι

set_option hygiene false in
local notation "MPS[" t "]" => mergedIncl (Xc := BXY) (stepOne S.outer Y.O (cellPair₀ Y))
  (show Matrix ((S.outer.X false × S.outer.X true) × WuS[t])
    ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) L).G.code t).H ℂ from ofEquiv (eS[t]) * EmS[t])

end RNatCell

end SymPlGH.Evaluation.Odd.Record
