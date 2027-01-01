module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameWiring
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Util.KernelParts
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.NotationBent
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Util.CtorTerms

/-!
# The frame parts of the data of the host of the cell from the facts still to be given (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

At the cell's own codes, `rnatBentFrameParts_of_rest` gives the frame parts (`RNatBentFrameParts`) from the double
crossing of the uncut host (`RNatHostLiftCore`), the inputs of the projection rule (`RNatBentRuleInputs`) and the
facts still to be given (`RNatBentFrameRest`), and `rnatBentCellData_of_rest` the data of the host of the cell.
The applications of the large statements are checked by the kernel (`kapp%`, `kappr%`, `kex%`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix
open scoped BentInputs

open scoped Notation.NC Notation.NpC Notation.EbC Notation.hδC_2 Notation.hcC Notation.lawsC Notation.WFPC Notation.KWC
  Notation.hFC RNatCell.Notation.ExtCY_2 RNatCell.Notation.EActY RNatCell.Notation.LiftsY_2 RNatCell.Notation.URealY_2
  RNatCell.Notation.FixY_2 RNatCell.Notation.HutY_2 RNatCell.Notation.StrandY_2 RNatCell.Notation.scR
  RNatCell.Notation.LcR_NR_etc Notation.EJ RNatCell.Notation.EbR

set_option hygiene false in
local notation "scK" => kapp% (RNatCell.cellSorts cell Hg) Hz comp

set_option hygiene false in
local notation "NS" => openedNewCodes (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L

set_option hygiene false in
local notation "NpS" => cellPlacement cell (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L

set_option hygiene false in
local notation "BICp" => (kctor% (RNatCell.CellBentInputs cell (cellPlacement cell (cellCodes cell
  (cell.sortsLeftD hper (scK) kc Dd)) L) R' X
    (H.refinedExtended HL LR) hK hO)
  hN
  (lt_trans one_lt_two hper)
  hNe
  hNm
  hNu
  RNatSort.centre
  hZ
  (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) R'
    X (H.refinedExtended HL LR) hK hE hR hO
    (zs := RNatSort.centre) (hZ := hZ))
  Rr₀.hcd
  Rr₀.hQs
  (RNatCell.host_wireSymm_all cell (openedNewCodes (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) R' X
    (H.refinedExtended HL LR) (RNatCell.wholeHostCode cell)
    (RNatCell.hostLetterPassesWhole cell)
    (RNatCell.host_twoPairSymm cell (RNatCell.wholeHostCode cell) (RNatCell.hostLetterPassesWhole cell) hcore₀))
  (kappr% (@RNatCell.cellWirePass₀_whole_centreCopy) cell (cell.sortsLeftD hper (scK) kc Dd) L R' RNatSort.centre hZ
    X (H.refinedExtended HL LR) hK hO (RNatCell.cellSrcUL cell X) hper Hz hLz
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ))
    (RNatCell.cellBlockRoot cell X)
    ((fun i => X.unbend_obimod (H.refinedExtended HL LR) false
      (Rr₀.hcd i).obimod_c) : _))
  (RNatCell.cellBentInputsBP cell (cellPlacement cell (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) R' X
    (H.refinedExtended HL LR) hK hO hN (lt_trans one_lt_two hper)
    hNe hNm hNu RNatSort.centre hZ
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ)) Rr₀)
  (RNatCell.cellBentInputsBP_obimodN (cellPlacement cell (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) hK hO
    hN (lt_trans one_lt_two hper)
    hNe hNm hNu RNatSort.centre hZ
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ)) Rr₀ hNB hNC)
  (RNatCell.cellBentInputsBP_passesN (cellPlacement cell (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) hK hO
    hN (lt_trans one_lt_two hper)
    hNe hNm hNu RNatSort.centre hZ
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ)) Rr₀ hNB hNC hnat)
  (RNatCell.cellBentInputsBP_physN (cellPlacement cell (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L)
    (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg)
    ((cellPlacement cell (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L).refinedReadersActual cell.xfer
      cell.roots C cell.conj cell.keep R' X
      (J R').1.toOpenedCompReaders hmem ((J R').2.1 X) (RNatCell.cellPlacement_jActualAdj cell _ L _) hHA rfl)
    hK hO hN (lt_trans one_lt_two hper) hNe hNm hNu RNatSort.centre hZ
    (RNatCell.centreCopyField_zWord (openedNewCodes (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd)) L) R'
      X (H.refinedExtended HL LR) hK hE hR hO
      (zs := RNatSort.centre) (hZ := hZ)) Rr₀ hav hsupp hNB hNC)
  (RNatCell.HeadsAtOpened.vSel cell H HL LR))

/-- **The frame parts of the data of the host of the cell from the facts still to be given**
(Lemmas 15.16 and 15.17): at the cell's own codes, the naturality of the uncut host from the bridges
of the realizations of
the codes, the code of the centre at its sort, the passage of the copies of the centre through the wire letters and
the realized copies of the centre at the bend frame. -/
theorem rnatBentFrameParts_of_rest (hcore : RNatHostLiftCore) (hrule : RNatBentRuleInputs) (hr : RNatBentFrameRest) :
    RNatBentFrameParts := by
  delta RNatBentFrameParts RNatBentAtFrames
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc
    hrank hK
    hO hR hE hD hav hsupp
  have hLc₀ : cell.OwnCodesJ Lc :=
    neZero_transport (fun i => @RNatCell.OwnCodesJ q P Rp D (2 ^ s) i pair S C finite _ _ cell Lc) _ _ hLc
  refine hLc₀.elim fun hper hLc₁ => hLc₁.elim fun Hg hLc₂ => hLc₂.elim fun Hz hLc₃ => hLc₃.elim fun comp hLc₄ =>
    hLc₄.elim fun kc hLc₅ => hLc₅.elim fun Dd hLc₆ => hLc₆.elim fun hB hLc₇ => hLc₇.elim fun hJ hEq => ?_
  subst hEq
  have hbr := kapp% (RNatCell.cellSorts_realizedBridge_bridged cell hper Hg) Hz comp hB
  have hLz : cell.sortsLeftD hper (scK) kc Dd RNatSort.centre =
      kapp% (RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell) hper)
        Hz := by
    kernel_refl
  have hZ := RNatCell.cell_centre_code cell (cell.sortsLeftD hper (scK) kc Dd) L
    (RNatCell.zWordCode cell) hLz
  have hN := fun b => RNatCell.cellNatural_diagPass cell hper (scK) kc Dd L R' X (EJ) hbr b
  have hNe := RNatCell.cellNatural_diagE cell hper (scK) kc Dd L R' X (EJ) hbr
  have hNm := RNatCell.cellNatural_diagMul cell hper (scK) kc Dd L R' X (EJ) hbr
  have hNu := RNatCell.cellNatural_diagUnit cell hper (scK) kc Dd L R' X (EJ) hbr
  have hNB := fun b x => RNatCell.cellNatural_blockPass_diag cell hper (scK) kc Dd L R' X
    (EJ) hbr b x
  have hNC := fun b => RNatCell.cellNatural_cellChart_diag cell hper (scK) kc Dd L R' X (EJ) hbr b
  have hnat := fun b k => RNatCell.natW_otwist_cellChartRec_diag cell hper (scK) kc Dd L
    R' X (EJ) hbr hK hO b k
  have hcore' := hcore C hs finite roots pair S cell
  refine (kapp% (@hr) q P Rp D s C hs finite roots pair inR inL S cell (cell.sortsLeftD hper (scK) kc Dd) L (@J) hLc hNc
    hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore' hNB hNC
    hnat).elim fun Rr hP => ?_
  refine (kapp% (@hrule) q P Rp D s C hs finite roots pair inR inL S cell hper Hg Hz comp kc Dd hB hJ L (@J) Cd k'
    R' X hmem H HL LR hHA hcnt (fun j => hrank (RNatSort.comp j) j HEq.rfl) hK hO hR hE).elim
    fun hPA h₁ => h₁.elim fun hLA h₂ => h₂.elim fun hC2 hcopy => ?_
  have hF := RNatCell.centreCopyField_zWord _ R' X (EJ) hK hE
    hR hO (zs := RNatSort.centre) (hZ := hZ)
  have hc₀ := fun i => RNatCell.uRealized_cellCentreCopy cell _ L R' X (EJ) hK hO
    (RNatCell.zWordCode cell) hLz hF (RNatCell.cellBlockRoot cell X) i
  have hper₁ : 1 < 2 ^ s := lt_trans one_lt_two hper
  have hδ₀ := (cellPlacement cell _ L).refinedReadersActual cell.xfer cell.roots C cell.conj cell.keep R' X
    (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)
    (RNatCell.cellPlacement_jActualAdj cell _ L (J R').1.toOpenedCompReaders) hHA rfl
  have hcore₀ : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell) := by
    kernel_exact hcore C hs finite roots pair S cell
  have Rr₀ : RNatCell.CellBentRest cell (NpS) R' X (EJ) hK hO RNatSort.centre hZ hF := by kernel_exact Rr
  have hw := kappr% (@RNatCell.cellWireCellUnit_projRule_of_pinRule) cell (NS) R'
    (NpS) cell.xfer cell.roots cell.conj cell.keep X (EJ) hK hO
    (fun t => (scK t).U) (cell.sortsCoordsD hper (scK) kc Dd)
    (fun t => (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd) t).emb)
    (RNatCell.wholeHostCode cell) (RNatCell.hostLetterPassesWhole cell) (fun _ => rfl) (RNatCell.cellSrcUL cell X) hN
    hper₁ (RNatCell.cellSrcU_hom cell (NpS) hper₁)
    (RNatCell.cellSrcU_dual_hom cell (NpS) hper₁) (RNatCell.cellSrcUL_emb cell X)
    hNe hNm hNu (RNatCell.bentCellOrbit cell (NS) R' X (EJ))
    ((kapp% (RNatCell.bentCentreLabels (NS) R') RNatSort.centre) X (EJ))
    (fun j => RNatCell.centreCopy (EJ) hK hO hF
      (RNatCell.cellBlockRoot cell X) j)
    (fun j => (X.adjoinWireDatum (EJ) false).conj
        (X.ι (RNatCell.wholeHostCode cell).b_field.choose * (X.ι (RNatCell.zWordCode cell).b_field.choose)⁻¹) •
      RNatCell.centreSupp (EJ) hK hO hF
        (RNatCell.cellBlockRoot cell X) j (RNatCell.hostDB cell))
    (RNatCell.hostDB cell) (RNatCell.cellBlockRoot cell X) Rr.hcd Rr.hQs (RNatCell.cellBlockRoot_spec cell X)
    (RNatCell.bent_hstabm cell (NS) R' (RNatCell.wholeHostCode cell) X
      (EJ) hK hO)
    (RNatCell.bent_hstabc cell (NS) R' (RNatCell.zWordCode cell) RNatSort.centre hZ X
      (EJ) hK hO hF (RNatCell.cellBlockRoot cell X))
    (RNatCell.bent_hstabs_host cell (NpS) R' X (EJ) hK hO (RNatCell.zWordCode cell)
      RNatSort.centre hZ hF)
    hPA hLA (cell.sortsLeftD_relMixOpened hper (scK) kc Dd L)
    (fun t => (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd) t).embIso)
    hC2 hcopy
  exact kex% (BICp) hw hc₀ (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) hδ₀ (hcC)
    (kapp% ((BICp).data.readers (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) hδ₀ hsupp) hw)
    (kapp% ((BICp).data.physVacua (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) hδ₀ hav
      hsupp) hc₀)
    (kapp% hP (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) hδ₀ (hcC) hw hc₀)

/-- **The data of the host of the cell at every record frame from the facts still to be given**
(Lemmas 15.16, 15.17, 15.19 and 15.24). -/
theorem rnatBentCellData_of_rest (hcore : RNatHostLiftCore) (hrule : RNatBentRuleInputs) (hr : RNatBentFrameRest) :
    RNatBentCellData :=
  rnatBentCellData_of_frameParts (rnatBentFrameParts_of_rest hcore hrule hr)

/-- **The frame parts of the data of the host of the cell with the member laws from the facts still to be given**
(Lemmas 15.16, 15.17 and 15.24): as `rnatBentFrameParts_of_rest`, with the member laws and the
positions and carriers at the class corners. -/
theorem rnatBentFramePartsMem_of_rest (hcore : RNatHostLiftCore) (hrule : RNatBentRuleInputs)
    (hr : RNatBentFrameRestMem) : RNatBentFramePartsMem := by
  delta RNatBentFramePartsMem RNatBentAtFrames
  intro q P Rp D s C hs finite roots pair inR inL S cell Lc L J hLc hNc Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc
    hrank hK
    hO hR hE hD hav hsupp
  have hLc₀ : cell.OwnCodesJ Lc :=
    neZero_transport (fun i => @RNatCell.OwnCodesJ q P Rp D (2 ^ s) i pair S C finite _ _ cell Lc) _ _ hLc
  refine hLc₀.elim fun hper hLc₁ => hLc₁.elim fun Hg hLc₂ => hLc₂.elim fun Hz hLc₃ => hLc₃.elim fun comp hLc₄ =>
    hLc₄.elim fun kc hLc₅ => hLc₅.elim fun Dd hLc₆ => hLc₆.elim fun hB hLc₇ => hLc₇.elim fun hJ hEq => ?_
  subst hEq
  have hbr := kapp% (RNatCell.cellSorts_realizedBridge_bridged cell hper Hg) Hz comp hB
  have hLz : cell.sortsLeftD hper (scK) kc Dd RNatSort.centre =
      kapp% (RNatCell.cellLeftOpenedCode cell (RNatCell.zWordCode cell) (RNatCell.centreLetterPasses cell) hper)
        Hz := by
    kernel_refl
  have hZ := RNatCell.cell_centre_code cell (cell.sortsLeftD hper (scK) kc Dd) L
    (RNatCell.zWordCode cell) hLz
  have hN := fun b => RNatCell.cellNatural_diagPass cell hper (scK) kc Dd L R' X (EJ) hbr b
  have hNe := RNatCell.cellNatural_diagE cell hper (scK) kc Dd L R' X (EJ) hbr
  have hNm := RNatCell.cellNatural_diagMul cell hper (scK) kc Dd L R' X (EJ) hbr
  have hNu := RNatCell.cellNatural_diagUnit cell hper (scK) kc Dd L R' X (EJ) hbr
  have hNB := fun b x => RNatCell.cellNatural_blockPass_diag cell hper (scK) kc Dd L R' X
    (EJ) hbr b x
  have hNC := fun b => RNatCell.cellNatural_cellChart_diag cell hper (scK) kc Dd L R' X (EJ) hbr b
  have hnat := fun b k => RNatCell.natW_otwist_cellChartRec_diag cell hper (scK) kc Dd L
    R' X (EJ) hbr hK hO b k
  have hcore' := hcore C hs finite roots pair S cell
  refine (kapp% (@hr) q P Rp D s C hs finite roots pair inR inL S cell (cell.sortsLeftD hper (scK) kc Dd) L (@J) hLc hNc
    hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hHZ hHZc hK hO hR hE hD hav hsupp hN hNe hNm hNu hZ hcore' hNB hNC
    hnat).elim fun Rr hP => ?_
  refine (kapp% (@hrule) q P Rp D s C hs finite roots pair inR inL S cell hper Hg Hz comp kc Dd hB hJ L (@J) Cd k'
    R' X hmem H HL LR hHA hcnt (fun j => hrank (RNatSort.comp j) j HEq.rfl) hK hO hR hE).elim
    fun hPA h₁ => h₁.elim fun hLA h₂ => h₂.elim fun hC2 hcopy => ?_
  have hF := RNatCell.centreCopyField_zWord _ R' X (EJ) hK hE
    hR hO (zs := RNatSort.centre) (hZ := hZ)
  have hc₀ := fun i => RNatCell.uRealized_cellCentreCopy cell _ L R' X (EJ) hK hO
    (RNatCell.zWordCode cell) hLz hF (RNatCell.cellBlockRoot cell X) i
  have hper₁ : 1 < 2 ^ s := lt_trans one_lt_two hper
  have hδ₀ := (cellPlacement cell _ L).refinedReadersActual cell.xfer cell.roots C cell.conj cell.keep R' X
    (J R').1.toOpenedCompReaders hmem ((J R').2.1 X)
    (RNatCell.cellPlacement_jActualAdj cell _ L (J R').1.toOpenedCompReaders) hHA rfl
  have hcore₀ : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell) := by
    kernel_exact hcore C hs finite roots pair S cell
  have Rr₀ : RNatCell.CellBentRest cell (NpS) R' X (EJ) hK hO RNatSort.centre hZ hF := by kernel_exact Rr
  have hw := kappr% (@RNatCell.cellWireCellUnit_projRule_of_pinRule) cell (NS) R'
    (NpS) cell.xfer cell.roots cell.conj cell.keep X (EJ) hK hO
    (fun t => (scK t).U) (cell.sortsCoordsD hper (scK) kc Dd)
    (fun t => (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd) t).emb)
    (RNatCell.wholeHostCode cell) (RNatCell.hostLetterPassesWhole cell) (fun _ => rfl) (RNatCell.cellSrcUL cell X) hN
    hper₁ (RNatCell.cellSrcU_hom cell (NpS) hper₁)
    (RNatCell.cellSrcU_dual_hom cell (NpS) hper₁) (RNatCell.cellSrcUL_emb cell X)
    hNe hNm hNu (RNatCell.bentCellOrbit cell (NS) R' X (EJ))
    ((kapp% (RNatCell.bentCentreLabels (NS) R') RNatSort.centre) X (EJ))
    (fun j => RNatCell.centreCopy (EJ) hK hO hF
      (RNatCell.cellBlockRoot cell X) j)
    (fun j => (X.adjoinWireDatum (EJ) false).conj
        (X.ι (RNatCell.wholeHostCode cell).b_field.choose * (X.ι (RNatCell.zWordCode cell).b_field.choose)⁻¹) •
      RNatCell.centreSupp (EJ) hK hO hF
        (RNatCell.cellBlockRoot cell X) j (RNatCell.hostDB cell))
    (RNatCell.hostDB cell) (RNatCell.cellBlockRoot cell X) Rr.hcd Rr.hQs (RNatCell.cellBlockRoot_spec cell X)
    (RNatCell.bent_hstabm cell (NS) R' (RNatCell.wholeHostCode cell) X
      (EJ) hK hO)
    (RNatCell.bent_hstabc cell (NS) R' (RNatCell.zWordCode cell) RNatSort.centre hZ X
      (EJ) hK hO hF (RNatCell.cellBlockRoot cell X))
    (RNatCell.bent_hstabs_host cell (NpS) R' X (EJ) hK hO (RNatCell.zWordCode cell)
      RNatSort.centre hZ hF)
    hPA hLA (cell.sortsLeftD_relMixOpened hper (scK) kc Dd L)
    (fun t => (cellCodes cell (cell.sortsLeftD hper (scK) kc Dd) t).embIso)
    hC2 hcopy
  refine (kapp% hP (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) hδ₀ (hcC) hw hc₀).elim
    fun Mb hM => ?_
  exact kex% (BICp) hw hc₀ (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) hδ₀ (hcC)
    (kapp% ((BICp).data.readers (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) hδ₀ hsupp) hw)
    (kapp% ((BICp).data.physVacua (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) hδ₀ hav
      hsupp) hc₀)
    Mb hM.1 hM.2.1 hM.2.2.1 hM.2.2.2.1 hM.2.2.2.2.1 hM.2.2.2.2.2.1 hM.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.1
    hM.2.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.2 (RNatCell.conjLift_wholeUnit cell)

/-- **The data of the host of the cell with the member laws at every record frame from the facts still to be given**
(Lemmas 15.16, 15.17, 15.19 and 15.24). -/
theorem rnatBentCellDataMem_of_rest (hcore : RNatHostLiftCore) (hrule : RNatBentRuleInputs)
    (hr : RNatBentFrameRestMem) : RNatBentCellDataMem :=
  rnatBentCellDataMem_of_frameParts (rnatBentFramePartsMem_of_rest hcore hrule hr)

end SymPlGH.Evaluation.Odd.Record
