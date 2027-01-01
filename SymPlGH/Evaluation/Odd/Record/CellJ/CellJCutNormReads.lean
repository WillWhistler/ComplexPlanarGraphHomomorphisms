module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutStandard
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutFlatTrace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutOf
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCornerNorm
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The standard norm at the corners of the cut code from the readings of its range and product (Lemma 15.17)

Lemma 15.17 (the Gram `v v^* = n I`).

At the cell of a support pair, for an end-cut map `Dm` with the laws of the code on the cut range, when the cut range
and the product before scaling are read with the coordinates of the carrier cut range of block units of a fine
cut and of the carrier product between them:

* `jLiftCut_trace_unit_reads`: **the flat trace of the projection of the cut code on the lift word is the flat trace
  of `u^* u`** (`cellJCut_trace_unit_reads` at the two host letters, carried along the inclusion of the lift word);
* `jCutCornerUnitNorm_of_reads`: **the standard norm at every simple-unit corner** (`JCutCornerUnitNorm`);
* `jCutCornerUnitNorm_of_endCutReads`: the same when `Dm` is read from an end cut of a fine cut with the laws of an
  end cut (`CellEndCutReadsOf`), with the readings of the vacuum and of the cable (`jLiftCut_trace_unit`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.CTY Notation.CRY Notation.InclY Notation.EDagY Notation.PLiftY
  Notation.PairW SymPlGH.Evaluation.Odd.Record.Notation.CoY_cellJ Notation.PJY_2

set_option hygiene false in
local notation "QC2Y" => Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (PJY true)
  (PJY false)) (Detectors.PaddingPresentations.tensor (PJY true) (PJY false))

set_option hygiene false in
local notation "PXoY" => (PJY true).Xo ⊗ (PJY false).Xo

open scoped Notation.JCRY Notation.RawCY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The standard norm at every simple-unit corner of the code on the cut range** (Lemma 15.17), when the end-cut map
is read from an end cut of a fine cut with the laws of an end cut, with the readings of the vacuum and of the cable:
the flat trace of the projection is then that of `u^* u` (`jLiftCut_trace_unit`). -/
theorem jCutCornerUnitNorm_of_endCutReads (hE : Y.JCutWireNat Dm) (c : Fine.FineCut Y.d.conjMirror)
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (hr : CellEndCutReadsOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c Dm Dw Dc)
    (hv : CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer)
    (hcab : CellJCable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer c) :
    Y.JCutCornerUnitNorm Dm n h hE :=
  Y.jCutCornerUnitNorm_of_trace Dm n h hE (Y.jLiftCut_trace_unit Dm n h c hr hv hcab)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
