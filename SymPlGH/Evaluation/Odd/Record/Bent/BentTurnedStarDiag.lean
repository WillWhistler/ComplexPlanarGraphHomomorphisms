module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosHostBimod
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCommutantChart
public import SymPlGH.Evaluation.Odd.Selection.GradeCode
public import SymPlGH.Evaluation.Odd.Selection.Loops
public import SymPlGH.Core.SplitBlockUnitaryCoordinates
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartRealMul
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedActs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartConjLift
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPairCups
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitRecord
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomCapCore
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedStarCell
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentBlockScalarsOps
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockNaturalsDiag
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostIotaIncl
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeClosed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentLegCommOwn
public import SymPlGH.Util.KernelTactics
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The star of the elements of the cut units at the codes with the comparison codes on their sub-codes
(Lemmas 15.16 and 15.17)

Lemmas 13.27, 15.16 and 15.17.

The realized chart of the host letters into the middle pair is an opened bimodule map as soon as the identities and
the chart of the host letters are natural for the passages of the extra words (`obimod_hostChartPad_of_nat`, with
`obimod_realNat_rightUnitor_inv_of_nat`, `obimod_realNat_cellPadUnitors_of_nat`). At the codes of the cell with the
comparison codes on their pin-summed sub-codes (`sortsLeftD`), the codes of the cell's own codes, these naturalities
and those of the passages of the vacua, of the charts of the blocks, of the strands through the blocks and of the
inclusion of the vacuum letters hold by B2 and the bridges of the full codes (`cellNatural_diag_conjLift`,
`cellNatural_id_diag`, `cellNatural_blockPass_diag`, `cellNatural_cellChart_diag`, `cellNatural_strandPass_block_diag`),
and the scale of the chart is the value of an element of the record field (`exists_field_hostScale`). So
`cellTurnedStar_cell` gives the star of the elements of the cut units at the cell's own codes
(`rnatBentTurnedStar_diag`: `RNatBentTurnedStar`) with no premise beyond the data of the cell.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (hid : ∀ A : Detectors.Alpha.AWords (cellLObj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw), CellNatural Y (openedNewCodes Dt L) R' X E (𝟙 A))
  (hJN : CellNatural Y (openedNewCodes Dt L) R' X E Y.jHostChartL)

open scoped Notation.Rn Notation.RLaws Notation.RN_2 Notation.cw

include hid in
/-- **The inverse right unitor realizes to a bimodule map**: after it, the realization is that of the identity of
`A ⊗ 𝟙`, along the identification of the record words of `A` and `A ⊗ 𝟙`. -/
theorem obimod_realNat_rightUnitor_inv_of_nat (A : Detectors.Alpha.AWords (LObjY)) :
    (Rn).OBimod (RLaws) (RN (ρ_ A).inv (actual_rightUnitorInv (EActY) _)) := by
  have h0 : InducedCategory.Hom.hom (𝟙 (A ⊗ 𝟙_ _)) ∈ (EActY).actual := (EActY).id_mem _
  have h1 : ((ρ_ A).inv ≫ 𝟙 (A ⊗ 𝟙_ _)).hom ∈ (EActY).actual :=
    (EActY).comp_mem (actual_rightUnitorInv (EActY) _) h0
  have hb := obimod_realNat Y (openedNewCodes Dt L) R' X E hK hO h0
    (hid (A ⊗ 𝟙_ _))
  have hh : HEq (RN ((ρ_ A).inv ≫ 𝟙 (A ⊗ 𝟙_ _)) h1) (RN (𝟙 (A ⊗ 𝟙_ _)) h0) := by
    have e1 := realNatAt_rightUnitor_inv Y (openedNewCodes Dt L) R' X E hK hO h0 h1
      (cellWordEquiv Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _))
    have hA := appendIdx_cellWordEquiv Y (openedNewCodes Dt L) R' X E A (𝟙_ _)
    have hx : cellWord Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _) =
        cellWord Y (openedNewCodes Dt L) R' X E A ++ cellWord Y (openedNewCodes Dt L) R' X E (𝟙_ _) :=
      (cellWord_tensor Y (openedNewCodes Dt L) R' X E A (𝟙_ _)).symm
    have e2 := ocast_realNatAt Y (openedNewCodes Dt L) R' X E hK hO (𝟙 (A ⊗ 𝟙_ _)) h0 hx
      (rfl : cellWord Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _) = cellWord Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _))
      (cellWordEquiv Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _))
      (cellWordEquiv Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _))
    have hey : (Equiv.cast (congrArg (WordIdx (Rn).letterDim)
        (rfl : cellWord Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _) =
          cellWord Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _)).symm)).trans
          (cellWordEquiv Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _)) =
        cellWordEquiv Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _) := Equiv.ext fun _ => rfl
    have c1 := congrArg (fun ex => realNatAt Y (openedNewCodes Dt L) R' X E hK hO (𝟙 (A ⊗ 𝟙_ _)) h0 ex
      (cellWordEquiv Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _))) hA
    have c2 := congrArg (fun ey => realNatAt Y (openedNewCodes Dt L) R' X E hK hO (𝟙 (A ⊗ 𝟙_ _)) h0
      ((Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans
        (cellWordEquiv Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _))) ey) hey.symm
    have chain := c1.trans (c2.trans e2.symm)
    refine (heq_of_eq (e1.symm.trans (congrArg (RecordDatum.ocast (Rn)
      (List.append_nil (cellWord Y (openedNewCodes Dt L) R' X E A)) rfl) chain))).trans ?_
    exact (RecordDatum.heq_ocast _ _ _).trans (RecordDatum.heq_ocast _ _ _)
  have he := realNat_of_eq Y (openedNewCodes Dt L) R' X E hK hO (Category.comp_id ((ρ_ A).inv)) h1
    (actual_rightUnitorInv (EActY) _)
  have hw : cellWord Y (openedNewCodes Dt L) R' X E A = cellWord Y (openedNewCodes Dt L) R' X E (A ⊗ 𝟙_ _) :=
    (List.append_nil _).symm.trans (cellWord_tensor Y (openedNewCodes Dt L) R' X E A (𝟙_ _))
  exact RecordDatum.WholeLifts.obimod_of_heq hw rfl ((heq_of_eq he.symm).trans hh) hb

include hid in
/-- **The unitors padding the middle pair realize to a bimodule map.** -/
theorem obimod_realNat_cellPadUnitors_of_nat :
    (Rn).OBimod (RLaws) (RN (cellPadUnitors Y) (cellPadUnitors_actual Y)) := by
  have h0 : ((ρ_ (show Detectors.Alpha.AWords (LObjY) from FreeMonoidalCategory.of (Sum.inl false))).inv).hom ∈
      (EActY).actual := actual_rightUnitorInv (EActY) _
  have h1 : ((ρ_ (show Detectors.Alpha.AWords (LObjY) from FreeMonoidalCategory.of (Sum.inl true))).inv).hom ∈
      (EActY).actual := actual_rightUnitorInv (EActY) _
  have e := realNat_tensorHom Y (openedNewCodes Dt L) R' X E hK hO h0 h1
  have hb := RecordDatum.obimod_ocast (cellWord_tensor Y (openedNewCodes Dt L) R' X E _ _)
    (cellWord_tensor Y (openedNewCodes Dt L) R' X E _ _) (RecordDatum.obimod_otensor
    (obimod_realNat_rightUnitor_inv_of_nat Y Dt L R' X E hK hO hid
      (FreeMonoidalCategory.of (Sum.inl false) : Detectors.Alpha.AWords (LObjY)))
    (obimod_realNat_rightUnitor_inv_of_nat Y Dt L R' X E hK hO hid
      (FreeMonoidalCategory.of (Sum.inl true) : Detectors.Alpha.AWords (LObjY))))
  exact (congrArg (fun f => (Rn).OBimod (RLaws) f) e).mpr hb

include hid hJN in
/-- **The realized chart of the host letters into the middle pair is an opened bimodule map** (Lemma 15.16, at
the chart): `hΦ` of `crossed_on_turned_cell`. -/
theorem obimod_hostChartPad_of_nat : (Rn).OBimod (RLaws) (RN (hostChartPad Y) (hostChartPad_actual Y)) := by
  have hJ := jHostChartL_actual Y
  have hN := hJN
  have hbJ := obimod_realNat Y (openedNewCodes Dt L) R' X E hK hO hJ hN
  have hbU := obimod_realNat_cellPadUnitors_of_nat Y Dt L R' X E hK hO hid
  have e := ocomp_realNat Y (openedNewCodes Dt L) R' X E hK hO hJ (cellPadUnitors_actual Y)
  exact (congrArg (fun f => (Rn).OBimod (RLaws) f) e).mp (RecordDatum.obimod_ocomp hbU hbJ)

end RNatCell

section Star

open scoped BentInputs
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
  SymPlGH.Problem.CaiChen SymPlGH.Record PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

open Lean Meta Elab Tactic in
/-- `sorts_let n`: the local definition `n := RNatCell.cellSorts …`, the sorts of the cell read off from the goal; the
term is not elaborated again. -/
local elab "sorts_let " n:ident : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some e := ty.find? (fun x => x.isAppOf ``RNatCell.cellSorts && !x.hasLooseBVars)
    | throwError "sorts_let: no sorts in the goal"
  let g' ← g.define n.getId (← inferType e) e
  let (_, g'') ← g'.intro1P
  replaceMainGoal [g'']

open Lean Meta Elab Tactic in
/-- `star_close a₁ … aₙ`: closes a goal `RNatCell.CellTurnedStar …` by `RNatCell.cellTurnedStar_cell` at the
arguments of the goal and at `a₁ … aₙ`, each elaborated at its type; the kernel checks the application. -/
local elab "star_close " xs:(ppSpace colGt term:max)* : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  unless ty.isAppOf ``RNatCell.CellTurnedStar do throwError "star_close: the goal is not `CellTurnedStar`"
  let mut e := mkAppN (mkConst ``RNatCell.cellTurnedStar_cell ty.getAppFn.constLevels!) ty.getAppArgs
  let mut t ← inferType e
  for x in xs do
    t ← whnfCore t
    match t with
    | .forallE _ d b _ =>
      let v ← Term.elabTermEnsuringType x d
      Term.synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars v
      if v.hasExprMVar then throwErrorAt x "star_close: this argument has unassigned metavariables"
      e := mkApp e v
      t := b.instantiate1 v
    | _ => throwErrorAt x "star_close: too many arguments"
  g.assign e
  replaceMainGoal []

/-- **The elements of the cut units at the cell's own codes are fixed by the star**
(Lemmas 15.16 and 15.17): `RNatBentTurnedStar`. The cell's own codes carry the comparison codes on
their sub-codes; the naturality
premises of `cellTurnedStar_cell` hold there by B2 and the bridges of the full codes, the realized chart of the host
letters is an opened bimodule map by the naturality of the identities and of the chart, and the scale of the chart is
the value of an element of the record field. -/
theorem rnatBentTurnedStar_diag : RNatBentTurnedStar := by
  intro q P Rp D s C hs finite roots pair _ _ S cell Lc L J hLc hNc hper Hz hLz Cd k' R' X hmem H HL LR hHA hcnt hK hO
    hR hE hav hsupp hN hNe hNm hNu hZ hcore hNB hNC hnat Rr
  take_chain [hper', Hg, Hz', comp, kc, Dd, hB, hLc'] := hLc
  subst_eq hLc'
  have hbr := RNatCell.realizedBridge_cellSorts cell hper' Hg Hz' comp hB
  take_chain [t, ht] := RNatCell.exists_field_hostScale cell _ R' X
  have hJ := RNatCell.jHostChartL_actual cell
  sorts_let SC
  star_close t ht
    (fun b x => RNatCell.cellNatural_blockPass_diag cell hper' SC kc Dd L R' X _ hbr b x)
    (fun b => RNatCell.cellNatural_cellChart_diag cell hper' SC kc Dd L R' X _ hbr b)
    (fun x b => RNatCell.cellNatural_strandPass_block_diag cell hper' SC kc Dd L R' X _ hbr
      x b)
    (RNatCell.obimod_hostChartPad_of_nat cell _ L R' X _ hK hO
      (RNatCell.cellNatural_id_diag cell hper' SC kc Dd L R' X _ hbr)
      (RNatCell.cellNatural_diag_conjLift cell hper' SC kc Dd L R' X _ hbr hJ
        (RNatCell.conjLift_jHostChartL hJ)))
    (RNatCell.cellNatural_diag_conjLift cell hper' SC kc Dd L R' X _ hbr
      (RNatCell.cellHostIncl_actual_Y cell) (RNatCell.conjLift_hostIncl cell))

end Star

end SymPlGH.Evaluation.Odd.Record
