module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartMirrorPad
public import SymPlGH.Evaluation.Odd.Record.OPairingProjMirror
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacMulConjLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentStab
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCupPass
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of each block of the cell is the adjoint of its own mate at the record (Lemma 15.17)

Lemma 15.17 (the realization at the record), Lemma 15.17.

The realization at the record takes the unscaled mirror of the chart of a block (`RNatCell.cellChart_mirror₀`) to an
identity of opened maps (`RNatCell.cellChart_transport`): the adjoint of the realized chart beside the realized vacuum
projection `e_b`, bent through the realized unscaled form of the vacuum, is the realized chart bent through the realized
cap of `W Wᵛ` in the one-letter words. When the realized form is the nested cap of the block word cut by `e_b` on both
legs, `e_b` is its own mate for that cap, and the realized cap of `W Wᵛ` is the nested cap of the middle pair, the bend
of the realized chart is its adjoint (`RNatCell.cellChartRec_oadj_obend`). With the slot twists, which fix the letter
pairings, the adjoint of the mate of the chart of every block at every vacuum is the chart, b → b
(`RNatCell.cellChart_hchart`, the input `hchart` of `RecordVacua.turnBlockMirrorSame_of_parts`).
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
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.cw Notation.WY Notation.padIncl_2 Notation.posY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.Unit₀Y_2
  Notation.sY Notation.dB Notation.AWY Notation.Rb_3 Notation.lawsb_3 Notation.Wl

/-- The unscaled Frobenius form of a vacuum is actual. -/
theorem cellVacForm₀_actual (b : Bool) : (Y.cellVacForm₀ b).hom ∈ (EActY).actual :=
  (EActY).comp_mem (vacMul_actual Y b) ((EActY).adjoint_mem (cellUnitWord_actual Y b))

/-- **The realized vacuum projection of the block `b`** at the record word `[d, dᵛ, d, dᵛ]`. -/
abbrev cellVacIdRec (b : Bool) :
    (Rn).OMap [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]
      [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)] :=
  realNat Y N R' X E hK hO (𝟙 (blockWord Y b)) ((EActY).id_mem _)

set_option maxHeartbeats 1000000 in
/-- **The realization of the unscaled mirror of the chart of a block** (Lemma 15.17): the adjoint of
the realized chart beside the realized vacuum projection, through the realized form of the vacuum, is the realized chart
beside the identity of the middle pair, through the realized cap of `W Wᵛ`. -/
theorem cellChart_transport (b : Bool) (hC : (Y.cellPadCap).hom ∈ (EActY).actual) :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (blockWord Y b) (blockWord Y b)).symm rfl
          (realNat Y N R' X E hK hO (Y.cellVacForm₀ b) (cellVacForm₀_actual Y b)))
        (RecordDatum.otensor (RLaws)
          (RecordDatum.oadj (RLaws) (realNat Y N R' X E hK hO (cellChart Y b) (cellChart_actual Y b)))
          (realNat Y N R' X E hK hO (𝟙 (blockWord Y b)) ((EActY).id_mem _))) =
      RecordDatum.ocomp (RLaws)
        (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (Wl) (Wl)).symm rfl
          (realNat Y N R' X E hK hO (Y.cellPadCap) hC))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (Wl)))
          (realNat Y N R' X E hK hO (cellChart Y b) (cellChart_actual Y b))) := by
  have hc := cellChart_actual Y b
  have hca := (EActY).adjoint_mem hc
  have h1 : InducedCategory.Hom.hom (𝟙 (blockWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have h1W : InducedCategory.Hom.hom (𝟙 (Wl)) ∈ (EActY).actual := (EActY).id_mem _
  have hF := cellVacForm₀_actual Y b
  have hW : ((AWY).adjoint (cellChart Y b) ▷ blockWord Y b).hom ∈ (EActY).actual :=
    (EActY).whiskerRight_mem _ hca
  have hV : ((Wl) ◁ cellChart Y b).hom ∈ (EActY).actual := (EActY).whiskerLeft_mem _ hc
  have e0 := realNat_of_eq Y N R' X E hK hO (Y.cellChart_mirror₀ b) ((EActY).comp_mem hW hF)
    ((EActY).comp_mem hV hC)
  -- the left side
  have l1 := ocomp_realNat Y N R' X E hK hO hW hF
  have l2 := realNat_of_eq Y N R' X E hK hO (MonoidalCategory.tensorHom_id ((AWY).adjoint (cellChart Y b))
    (blockWord Y b)).symm hW (actual_tensorHom_cell Y hca h1)
  have l3 := realNat_tensorHom Y N R' X E hK hO hca h1
  have l4 := oadj_realNat Y N R' X E hK hO hc hca
  have hL : HEq (realNat Y N R' X E hK hO (((AWY).adjoint (cellChart Y b) ▷ blockWord Y b) ≫ Y.cellVacForm₀ b)
      ((EActY).comp_mem hW hF))
      (RecordDatum.ocomp (RLaws)
        (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (blockWord Y b) (blockWord Y b)).symm rfl
          (realNat Y N R' X E hK hO (Y.cellVacForm₀ b) hF))
        (RecordDatum.otensor (RLaws)
          (RecordDatum.oadj (RLaws) (realNat Y N R' X E hK hO (cellChart Y b) hc))
          (realNat Y N R' X E hK hO (𝟙 (blockWord Y b)) h1))) := by
    refine (heq_of_eq l1.symm).trans (RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm
      (cellWord_tensor Y N R' X E _ _).symm rfl (RecordDatum.heq_ocast _ _ _).symm ?_)
    refine (heq_of_eq (l2.trans l3)).trans ((RecordDatum.heq_ocast _ _ _).trans ?_)
    exact heq_of_eq (congrArg (fun t => RecordDatum.otensor (RLaws) t
      (realNat Y N R' X E hK hO (𝟙 (blockWord Y b)) h1)) l4.symm)
  -- the right side
  have r1 := ocomp_realNat Y N R' X E hK hO hV hC
  have r2 := realNat_of_eq Y N R' X E hK hO (MonoidalCategory.id_tensorHom (Wl) (cellChart Y b)).symm hV
    (actual_tensorHom_cell Y h1W hc)
  have r3 := realNat_tensorHom Y N R' X E hK hO h1W hc
  have r4 : realNat Y N R' X E hK hO (𝟙 (Wl)) h1W = RecordDatum.oid (RLaws) (cellWord Y N R' X E (Wl)) :=
    (realNat_eq_realNatAt Y N R' X E hK hO _ _).trans
      (realNat_id_wire Y N R' X E hK hO ⟨wireListWord_wire Y [false], wireListWord_wire Y [true]⟩)
  have hR : HEq (realNat Y N R' X E hK hO (((Wl) ◁ cellChart Y b) ≫ Y.cellPadCap) ((EActY).comp_mem hV hC))
      (RecordDatum.ocomp (RLaws)
        (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (Wl) (Wl)).symm rfl
          (realNat Y N R' X E hK hO (Y.cellPadCap) hC))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (Wl)))
          (realNat Y N R' X E hK hO (cellChart Y b) hc))) := by
    refine (heq_of_eq r1.symm).trans (RecordDatum.heq_ocomp (cellWord_tensor Y N R' X E _ _).symm
      (cellWord_tensor Y N R' X E _ _).symm rfl (RecordDatum.heq_ocast _ _ _).symm ?_)
    refine (heq_of_eq (r2.trans r3)).trans ((RecordDatum.heq_ocast _ _ _).trans ?_)
    exact heq_of_eq (congrArg (fun t => RecordDatum.otensor (RLaws) t
      (realNat Y N R' X E hK hO (cellChart Y b) hc)) r4)
  exact eq_of_heq (hL.symm.trans ((heq_of_eq e0).trans hR))

open scoped Notation.PBn Notation.PYn

/-- The snake identities of the datum with the wire hold at the bent datum, which differs only in its coupons. -/
theorem snake_bend (snake : (Rn).Snake) : (Rb).Snake :=
  ⟨snake.snake_left, snake.snake_right⟩

open scoped Notation.PBb

set_option hygiene false in
local notation "PYb" => RecordDatum.OPairing.midPair
  (RecordDatum.OPairing.ofLetter (lawsb) (snake_bend N R' X E snake) (cw true))
  (RecordDatum.OPairing.dualLetter (lawsb) (snake_bend N R' X E snake) (cw true) rfl)

open scoped Notation.Ob_2

variable (snake : (Rn).Snake) (b : Bool) (hNC : CellNatural Y N R' X E (cellChart Y b))
  (hNe : CellNatural Y N R' X E (𝟙 (blockWord Y b))) (hC : (Y.cellPadCap).hom ∈ (EActY).actual)

/-- **The realized vacuum projection of a block is its own mate for the nested cap of the block word** (Lemma 15.17):
the per-block input `hEt` of the mirror of the chart. -/
def CellVacSelfMate : Prop :=
  RecordDatum.ocomp (RLaws) (PBn).cap (RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO b)
      (RecordDatum.oid (RLaws) [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)])) =
    RecordDatum.ocomp (RLaws) (PBn).cap (RecordDatum.otensor (RLaws)
      (RecordDatum.oid (RLaws) [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)])
      (cellVacIdRec Y N R' X E hK hO b))

/-- **The realized unscaled form of a vacuum is the nested cap of the block word cut by the vacuum projection on both
legs** (Lemma 15.17): the per-block input `hcX` of the mirror of the chart. -/
def CellVacFormCap : Prop :=
  RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (blockWord Y b) (blockWord Y b)).symm rfl
      (realNat Y N R' X E hK hO (Y.cellVacForm₀ b) (cellVacForm₀_actual Y b)) =
    RecordDatum.ocomp (RLaws) (PBn).cap (RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO b)
      (cellVacIdRec Y N R' X E hK hO b))

/-- **The realized cap of `W Wᵛ` in the one-letter words is the nested cap of the middle pair `[dᵛ, d]`**
(Lemma 15.17): the input `(R1)` of the mirror of the chart. -/
def CellPadCapRead : Prop :=
  RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (Wl) (Wl)).symm rfl
      (realNat Y N R' X E hK hO (Y.cellPadCap) hC) = (PYn).cap

set_option maxHeartbeats 1000000 in
include hNC hNe in
/-- **The bend of the realized chart of a block is its adjoint** (Lemma 15.17), for the nested
pairings of the block word and of the middle pair, from the per-block inputs. -/
theorem cellChartRec_oadj_obend (hEt : CellVacSelfMate Y N R' X E hK hO snake b)
    (hcX : CellVacFormCap Y N R' X E hK hO snake b) (hR1 : CellPadCapRead Y N R' X E hK hO snake hC) :
    RecordDatum.oadj (RLaws) (RecordDatum.OPairing.obend (PBn) (PYn) (cellChartRec Y N R' X E hK hO b)) =
      cellChartRec Y N R' X E hK hO b := by
  have hc := cellChart_actual Y b
  have hid : InducedCategory.Hom.hom (𝟙 (blockWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hf := obimod_realNat Y N R' X E hK hO hc hNC
  have he := obimod_realNat Y N R' X E hK hO hid hNe
  have hfe := (ocomp_realNat Y N R' X E hK hO hid hc).trans
    (realNat_of_eq Y N R' X E hK hO (Category.id_comp (cellChart Y b)) _ hc)
  have hea := (oadj_realNat Y N R' X E hK hO hid ((EActY).adjoint_mem hid)).trans
    (realNat_of_eq Y N R' X E hK hO ((AWY).adjoint_id (blockWord Y b)) _ hid)
  have hee := (ocomp_realNat Y N R' X E hK hO hid hid).trans
    (realNat_of_eq Y N R' X E hK hO (Category.id_comp (𝟙 (blockWord Y b))) _ hid)
  have T := cellChart_transport Y N R' X E hK hO b hC
  unfold CellVacSelfMate at hEt
  unfold CellVacFormCap at hcX
  unfold CellPadCapRead at hR1
  rw [hcX, hR1] at T
  exact RecordDatum.OPairing.oadj_obend_of_proj (PBn) (PYn) hf he hfe hea hee hEt T

set_option maxHeartbeats 1000000 in
include hNC hNe in
/-- **The adjoint of the mate of the chart of a block at every vacuum is the chart** (Section 15), b
→ b: at the bent datum, for the nested pairing of the block word and that of the middle pair, the slot
twist of the realized chart of the block `b` at the vacuum `v` is the adjoint of its own mate. This is the input
`hchart` of `RecordVacua.turnBlockMirrorSame_of_parts` with `P₁` the letter pairing of `d` and `P₂` that of `dᵛ`. -/
theorem cellChart_hchart (hEt : CellVacSelfMate Y N R' X E hK hO snake b)
    (hcX : CellVacFormCap Y N R' X E hK hO snake b) (hR1 : CellPadCapRead Y N R' X E hK hO snake hC) (v : (Ob).V) :
    mateAdjoint (RecordDatum.wordDagger (lawsb)) (PBb).P (PYb).P
        (RecordDatum.wordRd (lawsb) (RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y N R' X E hK hO b))) =
      RecordDatum.wordRd (lawsb) (RecordDatum.otwist (lawsb) ((Ob).shift v) (cellChartRec Y N R' X E hK hO b)) := by
  have hf := obimod_toBend N R' X E (obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) hNC)
  have core := cellChartRec_oadj_obend Y N R' X E hK hO snake b hNC hNe hC hEt hcX hR1
  have hfix : RecordDatum.oadj (lawsb) (RecordDatum.OPairing.obend (PBb) (PYb) (cellChartRec Y N R' X E hK hO b)) =
      cellChartRec Y N R' X E hK hO b := by
    kernel_exact core
  have h1 := RecordDatum.OPairing.fixed_ofLetter (laws := lawsb) (snake_bend N R' X E snake) (cw true)
    ((Ob).shift v)
  have h2 := RecordDatum.OPairing.fixed_dualLetter (laws := lawsb) (snake_bend N R' X E snake) (d := cw true) rfl
    ((Ob).shift v)
  exact RecordDatum.OPairing.mateAdjoint_wordRd_otwist_of_proj (PBb) (PYb) ((Ob).shift v)
    (RecordDatum.OPairing.fixed_block _ _ _ h1 h2) (RecordDatum.OPairing.fixed_midPair _ _ _ h1 h2) hf hfix

end RNatCell

end SymPlGH.Evaluation.Odd.Record
