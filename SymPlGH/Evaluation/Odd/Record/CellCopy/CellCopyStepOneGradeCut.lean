module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStepOneGradeGen
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyFamTransport
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyGradeCut
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamBothSymm
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The cut of the realized passage of the total-zero lifts of a position pair at the joint family
(Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

* `copyTransportE_cut`; `famBoth_tz_rincl_sub`, `grade_sq_factor`, `grade_sq_rule`: the total-zero lifts of `d` in the
  squares of the probes and the projection rule of the vacuum lift;
-/

@[expose] public section


set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 100000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.OrderedCoordinateMatrix
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.passcY

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.UC

without_info_trees
open scoped Notation.WC

without_info_trees
open scoped Notation.FmY

without_info_trees
open scoped Notation.c0Y

without_info_trees
set_option hygiene false in
local notation "ExtF0" => famExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y)

without_info_trees
open scoped Notation.hLY

without_info_trees
set_option hygiene false in
local notation "hWY" => wordReal_eq (ExtF0) (ExtCY) (hLY)

without_info_trees
open scoped Notation.TC

without_info_trees
open scoped Notation.uLY

without_info_trees
set_option hygiene false in
local notation "WTF" => BimCat.wordTwist (ExtF0) (ExtF0) (uLY)

without_info_trees
open scoped Notation.ActF

without_info_trees
set_option hygiene false in
local notation "SidesF0" => famSides Y.M Y.xfer Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y)

without_info_trees
set_option hygiene false in
local notation "FRealF0" => famUnitReal Y.M Y.xfer Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y)

without_info_trees
set_option hygiene false in
local notation "LiftF0" => Y.M.famLift Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL)
  (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (ActF)
  (famRangeM Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (famCup_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
  (famCap_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
  (famSeed_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (Prod.snd (c0Y)))
  (famZL_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (famZR_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (fam_shore_actual Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw)
  (pairAct_finite Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots) (c0Y)
  (famHb Y.M Y.xfer Y.d Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y))

without_info_trees
set_option hygiene false in
local notation "VacF0" => famVacLift Y.M Y.xfer Y.O
    (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (c0Y)

without_info_trees
set_option hygiene false in
local notation "BothF0" => fun (x : (Fin (FmY).hR ⊕ Fin (FmY).hL) ⊕ (Fin (FmY).hR ⊕ Fin (FmY).hL)) =>
  Sum.rec (motive := fun x => TotalZeroLift ((SidesF0) (Sum.elim id id x))) (fun k => (LiftF0) k) (fun k => (VacF0) k) x

without_info_trees
set_option hygiene false in
local notation "FB0" => Detectors.Alpha.liftFamily (D := ExtF0) (S := SidesF0) (side := Sum.elim id id)
  (fun k => ((FRealF0) k).toReal) (fun k => ((FRealF0) k).retract) (BothF0) (fun k => ((FRealF0) k).unit_retract)
  (famBoth_fix Y.M Y.xfer Y.d Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y)
    (famVacLift_fix Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw Y.d (c0Y)))
  (famHut Y.M Y.xfer Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (c0Y))
  (famBoth_law Y.M Y.xfer Y.d Y.O
      (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv (c0Y) Y.lxfer)

without_info_trees
open scoped Notation.GC

without_info_trees
open scoped Notation.ZC









without_info_trees
open scoped Notation.WL

without_info_trees
open scoped Notation.TL

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CTY


without_info_trees
set_option hygiene false in
local notation "FExtY0" => famExt Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y)

without_info_trees
open scoped Notation.FSidesY

without_info_trees
set_option hygiene false in
local notation "FUnitY0" => famUnitReal Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y)

without_info_trees
open scoped Notation.FVacY

without_info_trees
open scoped Notation.FRngY

without_info_trees
set_option hygiene false in
local notation "FAlphY0" => famVacAlphabet Y.M Y.xfer Y.d Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.hw (cellPair₀ Y)

without_info_trees
set_option hygiene false in
local notation "FObjY" => Detectors.Alpha.lobj (D := FExtY0) (S := FSidesY) (side := id) (FVacY)

without_info_trees
open scoped Notation.FFixY

without_info_trees
open scoped Notation.FHutY

without_info_trees
open scoped Notation.FLawY

without_info_trees
set_option hygiene false in
local notation "FEDagY0" => ReadWords.dagger (ReadWords.extRead (pairAct Y.M Y.xfer Y.O (corner_one Y.O.res)
  (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res
  Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite) ((FmY).toShores.read))
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius (corner_one Y.O.res)))

without_info_trees
set_option hygiene false in
local notation "FVF0" => Detectors.Alpha.liftFamily (D := FExtY0) (S := FSidesY) (side := id)
  (fun k => ((FUnitY0) k).toReal) (fun k => ((FUnitY0) k).retract) (FVacY) (fun k => ((FUnitY0) k).unit_retract)
  (FFixY) (FHutY) (FLawY)

without_info_trees
set_option hygiene false in
local notation "TX" x:max => (FAlphY0).rword (copyLiftLetter Y x)

without_info_trees
set_option hygiene false in
local notation "uX" x:max => (FAlphY0).rincl (copyLiftLetter Y x)

without_info_trees
open scoped Notation.symmB_2


without_info_trees
open scoped Notation.FixB

without_info_trees
open scoped Notation.HutB

without_info_trees
open scoped Notation.LawB


without_info_trees
open scoped Notation.FEWY


without_info_trees
open scoped Notation.FBWY


set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcExtF := ExtF0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcSidesF := SidesF0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcFRealF := FRealF0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcLiftF := LiftF0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcVacF := VacF0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcBothF := BothF0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcFB := FB0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcFExtY := FExtY0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcFUnitY := FUnitY0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcFAlphY := FAlphY0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcFEDagY := FEDagY0

set_option maxHeartbeats 1000000 in
/-- A name for a datum of the chart of all the shores of the cell. -/
noncomputable abbrev gcFVF := FVF0

without_info_trees
set_option hygiene false in
local notation "ExtF" => Y.gcExtF

without_info_trees
set_option hygiene false in
local notation "SidesF" => Y.gcSidesF

without_info_trees
set_option hygiene false in
local notation "FRealF" => Y.gcFRealF

without_info_trees
set_option hygiene false in
local notation "LiftF" => Y.gcLiftF

without_info_trees
set_option hygiene false in
local notation "VacF" => Y.gcVacF

without_info_trees
set_option hygiene false in
local notation "BothF" => Y.gcBothF

without_info_trees
set_option hygiene false in
local notation "FB" => Y.gcFB

without_info_trees
set_option hygiene false in
local notation "FExtY" => Y.gcFExtY

without_info_trees
set_option hygiene false in
local notation "FUnitY" => Y.gcFUnitY

without_info_trees
set_option hygiene false in
local notation "FAlphY" => Y.gcFAlphY

without_info_trees
set_option hygiene false in
local notation "FEDagY" => Y.gcFEDagY

without_info_trees
set_option hygiene false in
local notation "FVF" => Y.gcFVF

/-- **Two transported maps agreeing after a map agree after its transport**, read on coordinates. -/
theorem copyTransportE_cut {u v : FEWY} (R : u ⟶ u) (φ χ : u ⟶ v) (h : R ≫ φ = R ≫ χ) {I J : Type}
    [Fintype J] [DecidableEq J]
    (e₁ : I → Fin Y.O.k × Fine.wordTy (YB) ((FBWY) v)) (e₂ : J ≃ Fin Y.O.k × Fine.wordTy (YB) ((FBWY) u)) :
    (copyTransportE Y φ).submatrix e₁ e₂ * (copyTransportE Y R).submatrix e₂ e₂ =
      (copyTransportE Y χ).submatrix e₁ e₂ * (copyTransportE Y R).submatrix e₂ e₂ := by
  have e : copyTransportE Y φ * copyTransportE Y R = copyTransportE Y χ * copyTransportE Y R :=
    (copyTransportE_comp Y R φ).symm.trans ((congrArg (copyTransportE Y) h).trans (copyTransportE_comp Y R χ))
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).trans ((congrArg (fun M : Matrix (Fin Y.O.k × Fine.wordTy (YB)
    ((FBWY) v)) (Fin Y.O.k × Fine.wordTy (YB) ((FBWY) u)) ℂ => M.submatrix e₁ e₂) e).trans
      (Matrix.submatrix_mul_equiv _ _ _ _ _).symm)

without_info_trees
open scoped Notation.WSX

without_info_trees
set_option hygiene false in
local notation "AB0" => Detectors.Alpha.liftAlphabet (D := ExtF0) (S := SidesF0) (side := Sum.elim id id)
  (fun k => ((FRealF0) k).toReal) (fun k => ((FRealF0) k).retract) (BothF0) (fun k => ((FRealF0) k).unit_retract)
  (FixB)

set_option maxHeartbeats 1000000 in
/-- A name for the alphabet of the lifts of the joint family. -/
noncomputable abbrev gcAB := AB0

without_info_trees
set_option hygiene false in
local notation "AB" => Y.gcAB

without_info_trees
set_option hygiene false in
local notation "SqRd" => sqRincl (FExtY) ((FUnitY) (.inr d.1)).toReal.incl ((FUnitY) (.inl d.2)).toReal.incl

without_info_trees
set_option hygiene false in
local notation "PiZ" => (FB).pairRange (.inl (.inr d.1)) (.inl (.inl d.2))

without_info_trees
open scoped Notation.GWd

without_info_trees
open scoped Notation.K0

without_info_trees
open scoped Notation.XK

without_info_trees
set_option hygiene false in
local notation "IX" => (AB).ι (.inr (.inr (XK)))

without_info_trees
set_option hygiene false in
local notation "KZ" => (AB).rincl ((FB).pairW (.inl (.inr d.1)) (.inl (.inl d.2)))

set_option maxHeartbeats 4000000

set_option maxHeartbeats 200000


without_info_trees
set_option hygiene false in
local notation "JZ" => sqLiftIncl ((LiftF) (.inr d.1)).incl ((LiftF) (.inl d.2)).incl

without_info_trees
set_option hygiene false in
local notation "RsZ" => (FEDagY).adjoint (((IX) ⊗ₘ (SqRd)) ≫ ((ExtF).appendIso _ _).inv) ≫
  wordCross (ExtF) ((BothF) (XK)).letterPassage (SqRd) ≫ (((SqRd) ⊗ₘ (IX)) ≫ ((ExtF).appendIso _ _).inv)

set_option maxHeartbeats 4000000

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
