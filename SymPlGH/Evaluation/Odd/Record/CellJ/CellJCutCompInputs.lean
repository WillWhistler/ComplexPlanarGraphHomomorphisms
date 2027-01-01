module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutGramOf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutHostComm
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutNormReads
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The laws of the comparison code on the cut range at every cell from a reading of its end cut (Lemma 15.17)

Lemma 15.17 (the end cuts by the positions of `Z`; `J` an actual neutral object, the
product with Gram `n` on every component, `n ≤ q²`), Lemma 15.17 (the product `v / n^(1/2)` and the
unit), Lemma 15.23 (the square roots `√m`, `m ≤ q²`, in the field of the cell).

* `RNatCell.JCutLawFacts`, `RNatCell.JCutLawInputs`: an end-cut map `D` of the host letter at the cell read from an
  end cut `D_w` of a fine cut with the laws of an end cut opening a carrier map `D_c`, with the readings of the vacuum
  and of the cable, the cut range actual, `E_v D = E_v`, the end cut natural for the wires and the maps of `D_w`;
* `RNatCell.JCutLawInputs.toCompData`: **they give the laws of the comparison code on the cut range**, with the
  number of grades from the count of the Gram (`cJCutGram_count_cellOf`), the Frobenius identity read from the
  carriers (`cellJCutLaws_of_readsGramOf`), the scale in the field (`jScale_field`), and the crossing of the lift word
  fixing the carried product (`JCutLawInputs.comm`, from the standard norm at the corners and the host point);
* `cellsJCutCompData_of`: the same at every cell.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.FullCY Notation.EDagY Notation.InclY
  Notation.InclIso Notation.InclAct Notation.RY Notation.CoY Notation.JCRY Notation.PLL_2 Notation.JCMY Notation.EvY

/-- **The facts the laws of the comparison code on the cut range need of an end-cut map at the cell read from an end
cut of a fine cut** (Lemma 15.17): the reading (`CellEndCutReadsOf`), the readings of the vacuum and of the cable, the
cut range actual, the end cut fixing the vacuum, the end cut natural for the passages of the wires, and the maps of
the end cut of the fine cut (`EndCutMaps`). -/
structure JCutLawFacts (c : Fine.FineCut Y.d.conjMirror) (Dm : (CoY) ⟶ (CoY))
    (Dw : c.strands.hostObj ⟶ c.strands.hostObj) (Dc : c.cHost ⟶ c.cHost) : Prop where
  /-- The end-cut map is read from an end cut of the fine cut with the laws of an end cut opening a carrier map. -/
  reads : CellEndCutReadsOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw c Dm Dw Dc
  /-- The readings of the vacuum. -/
  hv : CellJVacReads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer
  /-- The reading of the cable at the fine cut. -/
  hcab : CellJCable Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer c
  /-- The cut range is actual. -/
  hact : (JCRY Dm) ∈ (EActY).actual
  /-- The end cut fixes the vacuum. -/
  hvac : (EvY) ≫ Dm = (EvY)
  /-- The end cut is natural for the passages of the wires. -/
  hE : Y.JCutWireNat Dm
  /-- The end cut of the fine cut has the maps of an end cut. -/
  maps : c.vacuum.EndCutMaps Dw


set_option maxHeartbeats 1000000 in
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **An end-cut map at the cell read from an end cut of a fine cut, with the facts the laws of the comparison code
on the cut range need** (Lemma 15.17; `JCutLawFacts`). -/
structure JCutLawInputs : Type 1 where
  /-- The fine cut the end cut is read from. -/
  c : Fine.FineCut Y.d.conjMirror
  /-- The end-cut map of the host letter at the cell. -/
  Dm : (CoY) ⟶ (CoY)
  /-- The end cut of the fine cut. -/
  Dw : c.strands.hostObj ⟶ c.strands.hostObj
  /-- The carrier map it opens. -/
  Dc : c.cHost ⟶ c.cHost
  /-- The facts. -/
  facts : Y.JCutLawFacts c Dm Dw Dc


variable {Y}

/-- **The number of grades of the comparison code on the cut range**, with its Gram (`cJCutGram_count_cellOf`). -/
theorem JCutLawInputs.gram (I : Y.JCutLawInputs) :
    ∃ n : ℕ, 0 < n ∧ n ≤ q ^ 2 ∧ (EDagY).adjoint (JCMY I.Dm) ≫ (JCMY I.Dm) = (n : ℂ) • (JCRY I.Dm) :=
  cJCutGram_count_cellOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    I.c I.facts.reads I.facts.hv I.facts.hcab I.facts.hact

/-- The number of grades. -/
def JCutLawInputs.n (I : Y.JCutLawInputs) : ℕ := I.gram.choose

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The laws of the comparison code on the cut range from the inputs** (Lemma 15.17): the Frobenius identity is
read from the carriers (`cellJCutLaws_of_readsGramOf`). -/
theorem JCutLawInputs.laws (I : Y.JCutLawInputs) : Y.JCutCodeLaws I.Dm I.n := by
  have hn := I.gram.choose_spec.1
  have hg := I.gram.choose_spec.2.2
  have a := cellJCutLaws_of_readsGramOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem
      Y.gradeVe_pos I.c I.facts.reads I.facts.hv I.facts.hcab I.n hg
  exact ⟨hn, a, I.facts.hact, I.facts.hvac⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
/-- **The scale of the product of the comparison code on the cut range is the value of a nonzero element of the
field** (Section 15), since `n ≤ q²`. -/
theorem JCutLawInputs.scale (I : Y.JCutLawInputs) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale I.n := by
  have h1 := I.gram.choose_spec.1
  have h2 := I.gram.choose_spec.2.1
  exact Y.jScale_field Y.roots₂ h1 h2

set_option maxRecDepth 8000 in
/-- **The crossing of the lift word fixes the carried product of the comparison code on the cut range**
(Lemma 15.17): the standard norm at the corners from the readings of the cut range and of the product
(`jCutCornerUnitNorm_of_endCutReads`) and the square of the host point fixed by the self-crossing
(`jCutHostComm_of_reads`) give it through the host point (`jCutLiftComm_of_hostPoint`). -/
theorem JCutLawInputs.comm (I : Y.JCutLawInputs) : Y.JCutLiftComm I.Dm I.n I.laws I.scale I.facts.hE :=
  Y.jCutLiftComm_of_hostPoint I.Dm I.n I.laws I.facts.hE I.c I.facts.hv I.facts.hcab I.scale
    (Y.jCutCornerUnitNorm_of_endCutReads I.Dm I.n I.laws I.facts.hE I.c I.facts.reads I.facts.hv I.facts.hcab)
    (Y.jCutHostComm_of_reads I.Dm I.n I.laws I.c I.facts.hv I.facts.hcab I.facts.reads I.facts.maps)

set_option maxRecDepth 8000 in
/-- **A choice of the laws of the comparison code on the cut range from the inputs** (Section 15). -/
def JCutLawInputs.toCompData (I : Y.JCutLawInputs) : Y.JCutCompData where
  Dm := I.Dm
  n := I.n
  h := I.laws
  hE := I.facts.hE
  hs := I.scale
  comm := I.comm

end RNatCell

/-- **A choice of the laws of the comparison code on the cut range at every cell from the inputs at every cell**
(Lemma 15.17). -/
def cellsJCutCompData_of
    (H : ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutLawInputs) :
    ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (_ : 1 < s) (finite : C.HasFiniteRawType), D.ConjugationRoots →
        ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          cell.JCutCompData :=
  fun C hs finite roots pair _ _ S cell => (H C hs finite roots pair S cell).toCompData

end SymPlGH.Evaluation.Odd.Record
