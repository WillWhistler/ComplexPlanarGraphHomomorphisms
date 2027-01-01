module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutWireRead
public import SymPlGH.Evaluation.Odd.Codes.CutWirePosRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The middle cut of `Wᵛ W` at the cell is the middle action of the position of the cell (Lemma 15.17)

Lemma 15.17 (the action on `Wᵛ e` and `eW` in the middle; `e = z^L_{l₀} z^R_{r₀}` the
indicator of the copied point pair).

The position `e` of the cell, acting in the middle of `Wᵛ W` (on the left of `W`), reads at the cell as the right
action of the copied point pair through the passage of the points past `Wᵛ`, beside `W` (`cellRead_midPos`): the range
of the cut wire of the cell at the copied point pair (`cellMidPos_eq_cutWire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.AlphY Notation.CRY_2 Notation.RngY
  Notation.JCY_2 Notation.BWY Notation.YB Notation.PBY Notation.TUPY Notation.EWY Notation.FRY Notation.WTY

/-! The readings at the cell used below, with the data of the cell. -/

open scoped Notation.CRcomp Notation.CRadj Notation.CRtens_CRid_etc Notation.CRwl Notation.CPmagic Notation.CLcoiso
  Notation.CWcoiso Notation.CRluw

set_option hygiene false in
local notation "PosY" => cellPosE Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "PosActY" => cellPosE_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "CRpos" => cellRead_cellPos_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv

open scoped Notation.PtY

/-- **The middle action of the position of the cell on `Wᵛ W`**: `e` on the left of `W`. -/
abbrev cellMidPos : (ExtCY).Wd ⊗ (ExtCY).W ⟶ (ExtCY).Wd ⊗ (ExtCY).W :=
  (ExtCY).Wd ◁ ((λ_ (ExtCY).W).inv ≫ ((PosY) ▷ (ExtCY).W) ≫ (λ_ (ExtCY).W).hom)

/-- The reading of the middle action of the position, on the coordinates `Fin q × Fin q`. -/
abbrev cellMidPosRead : Matrix (TUPY × (Fin q × Fin q)) (TUPY × (Fin q × Fin q)) ℂ := (CRY) (cellMidPos Y)

/-- **The middle action of the position of the cell reads as the right action of the copied point pair through the
passage of the points past `Wᵛ`, beside `W`** (Lemma 15.17). -/
theorem cellRead_midPos : cellMidPosRead Y =
    rtensorMat (passRightAct (copyReg TUPY) (unitaryPass (cellWdPass Y) (cellWdPass_unitary Y).1
      (cellWdPass_unitary Y).2) (Pi.single (PtY) 1)) (Fin q) := by
  have a0 := PosActY
  have aw := (EActY).whiskerRight_mem (ExtCY).W a0
  have aL := (EActY).leftUnitor_mem (ExtCY).W
  have aLi := ChainData.leftUnitor_inv_actual (act := EActY) (ExtCY).W
  have c1 := (CRcomp) aLi ((EActY).comp_mem aw aL)
  have c2 := (CRcomp) aw aL
  have l0 := cellRead_leftUnitor_hom_W Y
  have li := (CRluw) ((CLcoiso) false)
  have e0 := cellRead_whiskerRight_wire Y ((CLcoiso) false) a0
  have p0 := CRpos
  have x0 := c1.trans (congrArg₂ (· * ·) (c2.trans (congrArg₂ (· * ·) l0
    (e0.trans (congrArg (fun x => rtensorMat x (WTY ((ExtCY).letter false))) p0)))) li)
  have x1 := x0.trans (leftUnitor_pointProj (PtY))
  have w := (CRwl) ((CLcoiso) true) ((EActY).comp_mem aLi ((EActY).comp_mem aw aL))
  exact w.trans ((congrArg (ltensorMat (FRY (ExtCY).Wd)) x1).trans
    (ltensorMat_pointProj (cellWdPass_unitary Y).1 (cellWdPass_unitary Y).2 (PtY)))

/-- **The range of the cut wire of the cell at the copied point pair is the middle action of the position**: the
middle cut `Wᵛ e ⊗ e W`. -/
theorem cellMidPos_eq_cutWire {A : Selection.SuperCutAlgebra} (e : A.ι ≃ Fin q) :
    cellMidPosRead Y = cutWireF (cellWdPass Y) (PtY) e * (cutWireF (cellWdPass Y) (PtY) e)ᴴ :=
  (cellRead_midPos Y).trans
    (cutWireF_range (cellWdPass_unitary Y).1 (cellWdPass_unitary Y).2 (PtY) e).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
