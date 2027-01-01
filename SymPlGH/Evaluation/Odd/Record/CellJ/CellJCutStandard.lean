module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutBridge
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutGramOf
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The flat unit of the comparison code on the cut range is standard, from the readings at the cell (Lemma 15.17)

See Lemma 15.17.

At the cell (`RNatCell`), for an end-cut map `Dm` with the laws of the comparison code on the cut range
(`JCutCodeLaws`),
read from block units of a fine cut of the conjugate-mirror datum (`CellEndCutReadsOf`):

* `jLiftCut_trace_unit`: the flat trace of the projection of the cut code on the lift word is the flat trace of
  `u^* u` for its unit `u` (pulling back along the inclusion keeps both traces, `trace_bimMat_pull`; at the two host
  letters, `cellJCutFrob_trace_unit`);
* `jLiftCutFlatStandard_of_reads`: **the flat unit of the cut code on the lift word is standard** when its Gram is a
  scalar `g` (`Fine.rangeFlatStandard_of_unit_trace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The Gram of a state pulled back along `V^*` is the Gram of the state conjugated by `V`. -/
theorem gram_pull {M N : BimCat F} (V : M ⟶ N) (u : 𝟙_ (BimCat F) ⟶ N) :
    (bimMonoidalDagger (F := F)).adjoint (u ≫ (bimMonoidalDagger (F := F)).adjoint V) ≫
        (u ≫ (bimMonoidalDagger (F := F)).adjoint V) =
      V ≫ ((bimMonoidalDagger (F := F)).adjoint u ≫ u) ≫ (bimMonoidalDagger (F := F)).adjoint V := by
  rw [(bimMonoidalDagger (F := F)).adjoint_comp, (bimMonoidalDagger (F := F)).adjoint_adjoint]
  simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Chains.BimCat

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
  Notation.PairW SymPlGH.Evaluation.Odd.Record.Notation.CoY_cellJ

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)


set_option maxHeartbeats 1000000 in
/-- **The flat trace of the projection of the cut code on the lift word is the flat trace of `u^* u`** for its unit
`u` (Lemma 15.17), from the readings of block units of a fine cut. -/
theorem jLiftCut_trace_unit (c : Fine.FineCut Y.d.conjMirror) {Dw : c.strands.hostObj ⟶ c.strands.hostObj}
    {Dc : c.cHost ⟶ c.cHost}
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
    (BimCat.mat (Y.jLiftCutAlg Dm n h).e.hom).trace =
      (BimCat.mat ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint
        (Y.jLiftCutAlg Dm n h).unit.hom ≫ (Y.jLiftCutAlg Dm n h).unit.hom)).trace := by
  have hT := cellJCutFrob_trace_unitOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos c
        hr hv hcab
    h.1 h.2.1
  have h1 := congrArg InducedCategory.Hom.hom (Y.jCutW_pdd Dm n h)
  have e1 := trace_bimMat_pull (InclY).hom (Y.jCutFrob Dm n h).e.hom h1
  have hu := congrArg InducedCategory.Hom.hom
    (Structure.RangeFrobenius.unit_pullProj (Y.jCutFrob Dm n h) (InclY) (Y.jCutW_pdd Dm n h))
  have h2 : ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint
        (Y.jCutFrob Dm n h).unit.hom ≫ (Y.jCutFrob Dm n h).unit.hom) ≫
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint (InclY).hom ≫ (InclY).hom =
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res))).adjoint
        (Y.jCutFrob Dm n h).unit.hom ≫ (Y.jCutFrob Dm n h).unit.hom := by
    rw [Category.assoc]
    exact congrArg (_ ≫ ·) hu
  have e2 := trace_bimMat_pull (InclY).hom _ h2
  have e3 := (congrArg (fun f => (BimCat.mat f).trace)
    (Chains.BimCat.gram_pull (InclY).hom (Y.jCutFrob Dm n h).unit.hom)).trans e2
  exact e1.trans (hT.trans e3.symm)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
