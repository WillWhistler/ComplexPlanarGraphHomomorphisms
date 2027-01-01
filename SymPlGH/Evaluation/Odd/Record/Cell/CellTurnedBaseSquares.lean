module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRecordSquares
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedBaseReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentBlockPasses
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealNatCrossed
public import SymPlGH.Evaluation.Odd.Record.BendBaseReadings
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage laws of the turned actions at the base of the cell (Lemma 15.17)

Section 15 (the `C`-actions are natural for the code passages), Lemma 15.17 (the opposite action and the right
trace).

At the bent datum of the cell, for the realized passages of the lifts through `d = W` and their returns over `dᵛ`,
the realized charts of the blocks and the realized passages of the strands through the block words
(`cellCross x b`), the readings of the realized strand squares are the passage laws of
`oLeftModLaw_base_of_charts_cross` and `oRightModLaw_base_of_charts_cross`:

* `RNatCell.cellTurned_passD_natural`: **`(B ◁ ρ_b) ≫ r_x = (r_x ▷ B) ≫ (P ◁ γ_(x,b)) ≫ (ρ_b ▷ B)`** for the reading
  `r_x` of the passage of the lift `x` through `d`, `ρ_b` the right action of the block `b` through its chart and
  `γ_(x,b)` the reading of `cellCross x b`; at `x = b` it is the law `hn_b` with `τ_b = γ_(b,b)`, at
  `(x, b) = (false, true)` the law `h21` with `κ = γ_(false,true)`, at `(true, false)` the law `h12` with
  `c = γ_(true,false)`;
* `RNatCell.cellTurned_passDv_natural`: the mirror for the returns over `dᵛ`, with the reading of `cellRet x b`;
* `RNatCell.cellRet_eq_cellCross`: the realized return of the strand `x` over the word of `b` is the realized passage
  of the strand `b` through the word of `x`, the strands being symmetric (Section 15);
* `RNatCell.cellBraid_d_record`, `RNatCell.cellTurned_braid_d`: **the realized braid relation of the passages of the
  two lifts through `d`** and its reading, the law `hκP` with `κ` the reading of `cellCross false true`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A map between products natural for a detector passes the cable of its passages**: the identity for
`f : U ⊗ V ⟶ U' ⊗ V'` with the passages through the products expanded and the last associator moved to the right. -/
theorem natural_tensor_cable (Xq : DetectorPassage d) {U V U' V' : C} (f : U ⊗ V ⟶ U' ⊗ V') (h : Xq.Natural f) :
    (Xq.obj ◁ f) ≫ ((α_ Xq.obj U' V').inv ≫ ((Xq.pass U' ▷ V') ≫ ((α_ U' Xq.obj V').hom ≫ (U' ◁ Xq.pass V')))) =
      (α_ Xq.obj U V).inv ≫ ((Xq.pass U ▷ V) ≫ ((α_ U Xq.obj V).hom ≫ ((U ◁ Xq.pass V) ≫
        ((α_ U V Xq.obj).inv ≫ ((f ▷ Xq.obj) ≫ (α_ U' V' Xq.obj).hom))))) := by
  unfold DetectorPassage.Natural at h
  first | rw [Xq.tensor, Xq.tensor] at h | (rw [Xq.tensor] at h; dsimp only at h; rw [Xq.tensor] at h)
  have h2 := congrArg (· ≫ (α_ U' V' Xq.obj).hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
  exact h2

end SymPlGH.Evaluation.Odd.Chains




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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.StrandY_2 Notation.RN Notation.bwl_ADY_etc Notation.Rb_3 Notation.lawsb_3 Notation.dW_2 Notation.BW_MW
  Notation.PdW_PvW

/-- The return of the strand `x` over the word of the block `b` is the passage of the strand `b` through the word of
the block `x` (the strands are symmetric, Section 15). -/
theorem cellStrand_adjoint_swap (x b : Bool) :
    (Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint ((StrandY x).pass (blockWord Y b)) =
      (StrandY b).pass (blockWord Y x) :=
  have hs : (StrandY b).pass (blockWord Y x) ≫ (StrandY x).pass (blockWord Y b) = 𝟙 _ :=
    InducedCategory.hom_ext (Y.symm b x)
  (Category.id_comp _).symm.trans ((eq_whisker hs.symm _).trans ((Category.assoc _ _ _).trans
    ((whisker_eq _ ((StrandY x).unitary' (blockWord Y b))).trans (Category.comp_id _))))

/-- **The realized return of the strand `x` over the word of the block `b` is the realized passage of the strand `b`
through the word of `x`** (Section 15). -/
theorem cellRet_eq_cellCross (x b : Bool) :
    cellRet Y N R' X E hK hO x b = cellCross Y N R' X E hK hO b x :=
  realNat_of_eq Y N R' X E hK hO (cellStrand_adjoint_swap Y x b) ((EActY).adjoint_mem (cellStrand_pass_actual Y x _))
    (cellStrand_pass_actual Y b _)

variable (hcup : cupWire Y ∈ (EActY).actual) (hpiv : (Rn).PivotalBends')

set_option maxHeartbeats 1300000 in
include hcup hpiv in
/-- **The passage law of the turned actions at the base of the cell** (Section 15): the reading of the
realized passage of the lift `x` through `d` is natural for the right action of the block `b` through its chart,
through the reading of the realized passage of the strand `x` through the word of `b`. -/
theorem cellTurned_passD_natural (x b : Bool) (hNSx : CellNatural Y N R' X E (𝟙 (blockWord Y x)))
    (hNSb : CellNatural Y N R' X E (𝟙 (blockWord Y b))) (hNB : CellNatural Y N R' X E (blockPassMap Y x true))
    (hNC : CellNatural Y N R' X E (cellChart Y b))
    (hNX : CellNatural Y N R' X E ((StrandY x).pass (blockWord Y b))) :
    (BW ◁ Chains.algRightAct (MW).rightAct (RecordDatum.wordRd (lawsb) (cellChartRec Y N R' X E hK hO b))) ≫
        RecordDatum.wordRd (lawsb) (bentPassD₀ Y N R' X E hK hO x) =
      (α_ BW PdW BW).inv ≫ (RecordDatum.wordRd (lawsb) (bentPassD₀ Y N R' X E hK hO x) ▷ BW) ≫
        (α_ PdW BW BW).hom ≫ (PdW ◁ RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO x b)) ≫
        (α_ PdW BW BW).inv ≫
        (Chains.algRightAct (MW).rightAct (RecordDatum.wordRd (lawsb) (cellChartRec Y N R' X E hK hO b)) ▷ BW) := by
  have H := cellPassD_base_natural Y N R' X E hK hO hcup hpiv x b hNSx hNSb hNB hNC hNX
  have hD := obimod_cellBlockPass Y N R' X E hK hO x true hNB
  have hF := obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) hNC
  have hc := obimod_realNat Y N R' X E hK hO (cellStrand_pass_actual Y x (blockWord Y b)) hNX
  have e := ResolvedChargedData.bend_natural_reading_of_oid X E false (d := cw true) rfl
    (cellBlockPass Y N R' X E hK hO x true) (cellChartRec Y N R' X E hK hO b) (cellCross Y N R' X E hK hO x b) hD hF hc
    H
  exact e

set_option maxHeartbeats 1100000 in
include hcup hpiv in
/-- **The return law of the turned actions at the base of the cell** (Lemma 15.17): the reading
of the realized return of the lift `x` over `dᵛ` is natural for the left action of the block `b` through its chart,
through the reading of the realized passage of the strand `b` through the word of `x`. -/
theorem cellTurned_passDv_natural (x b : Bool) (hNSx : CellNatural Y N R' X E (𝟙 (blockWord Y x)))
    (hNSb : CellNatural Y N R' X E (𝟙 (blockWord Y b))) (hNB : CellNatural Y N R' X E (blockPassMap Y x false))
    (hNC : CellNatural Y N R' X E (cellChart Y b))
    (hNX : CellNatural Y N R' X E ((StrandY x).pass (blockWord Y b))) :
    (Chains.algLeftAct (MW).leftAct (RecordDatum.wordRd (lawsb) (cellChartRec Y N R' X E hK hO b)) ▷ BW) ≫
        RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (bentPassDv₀ Y N R' X E hK hO x)) =
      (α_ BW PvW BW).hom ≫
        (BW ◁ RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (bentPassDv₀ Y N R' X E hK hO x))) ≫
        (α_ BW BW PvW).inv ≫ (RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO b x) ▷ PvW) ≫
        (α_ BW BW PvW).hom ≫
        (BW ◁ Chains.algLeftAct (MW).leftAct (RecordDatum.wordRd (lawsb) (cellChartRec Y N R' X E hK hO b))) := by
  have H := cellPassDv_base_natural Y N R' X E hK hO hcup hpiv x b hNSx hNSb hNC hNX
  have hD := obimod_cellBlockPass Y N R' X E hK hO x false hNB
  have hF := obimod_realNat Y N R' X E hK hO (cellChart_actual Y b) hNC
  have hc : (Rn).OBimod (RLaws) (cellRet Y N R' X E hK hO x b) :=
    cast (congrArg (fun f => (Rn).OBimod (RLaws) f) (oadj_realNat Y N R' X E hK hO
      (cellStrand_pass_actual Y x _) ((EActY).adjoint_mem (cellStrand_pass_actual Y x _))))
      (RecordDatum.obimod_oadj (RLaws) (obimod_realNat Y N R' X E hK hO (cellStrand_pass_actual Y x _) hNX))
  rw [cellRet_eq_cellCross Y N R' X E hK hO x b] at H hc
  have e := ResolvedChargedData.bend_return_reading_of_oid X E false (d := cw true) rfl
    (cellBlockPass Y N R' X E hK hO x false) (cellChartRec Y N R' X E hK hO b) (cellCross Y N R' X E hK hO b x) hD hF
    hc H
  exact e

/-! ### The braid relation of the passages of the two lifts through `d` -/

/-- **The braid relation of the strands of the two lifts through the letter `d`** on the words over the alphabet
(Section 15): the passage of `false` through the cable of `true` and `d`, read through the tensor laws. -/
theorem cellStrand_braid_d :
    (blockWord Y false ◁ (StrandY true).pass (wireListWord Y [true])) ≫ ((α_ _ _ _).inv ≫
        (((StrandY false).pass (wireListWord Y [true]) ▷ blockWord Y true) ≫ ((α_ _ _ _).hom ≫
          (wireListWord Y [true] ◁ (StrandY false).pass (blockWord Y true))))) =
      (α_ _ _ _).inv ≫ (((StrandY false).pass (blockWord Y true) ▷ wireListWord Y [true]) ≫ ((α_ _ _ _).hom ≫
        ((blockWord Y true ◁ (StrandY false).pass (wireListWord Y [true])) ≫ ((α_ _ _ _).inv ≫
          (((StrandY true).pass (wireListWord Y [true]) ▷ blockWord Y false) ≫ (α_ _ _ _).hom))))) :=
  Chains.natural_tensor_cable (StrandY false) ((StrandY true).pass (wireListWord Y [true]))
    (Detectors.Alpha.liftStrand_braid (D := ExtCY) (S := (ExtCY).side) (side := id)
      (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
      (FixY) (HutY) Y.vacLaw false true (wireListWord Y [true]))

set_option maxHeartbeats 1600000 in
/-- **The realization of the braid relation through `d`** (Section 15): with the realized projections of the
block words beside the passages. -/
theorem cellBraid_d_record :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (cellCross Y N R' X E hK hO false true) :
            (Rn).OMap ([cw true] ++ (bwl ++ bwl)) ([cw true] ++ (bwl ++ bwl)))
          (RecordDatum.otensor (RLaws) (cellBlockPass Y N R' X E hK hO false true) (cellBlockE Y N R' X E hK hO true) :
            (Rn).OMap ((bwl ++ [cw true]) ++ bwl) (([cw true] ++ bwl) ++ bwl)))
        (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO false) (cellBlockPass Y N R' X E hK hO true true) :
          (Rn).OMap (bwl ++ (bwl ++ [cw true])) (bwl ++ ([cw true] ++ bwl))) =
      RecordDatum.ocomp (RLaws)
        (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (cellBlockPass Y N R' X E hK hO true true) (cellBlockE Y N R' X E hK hO false) :
            (Rn).OMap ((bwl ++ [cw true]) ++ bwl) (([cw true] ++ bwl) ++ bwl))
          (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO true) (cellBlockPass Y N R' X E hK hO false true) :
            (Rn).OMap (bwl ++ (bwl ++ [cw true])) (bwl ++ ([cw true] ++ bwl))))
        (RecordDatum.otensor (RLaws) (cellCross Y N R' X E hK hO false true) (RecordDatum.oid (RLaws) [cw true]) :
          (Rn).OMap ((bwl ++ bwl) ++ [cw true]) ((bwl ++ bwl) ++ [cw true])) := by
  have hPt := cellStrand_pass_actual Y true (wireListWord Y [true])
  have hPf := cellStrand_pass_actual Y false (wireListWord Y [true])
  have hC := cellStrand_pass_actual Y false (blockWord Y true)
  have nat := cellStrand_braid_d Y
  -- the left side: (A_f ◁ r_t) ≫ α⁻¹ ≫ (r_f ▷ A_t) ≫ α ≫ (P ◁ κ)
  have hL1 := actual_whiskerLeft_cell Y (blockWord Y false) hPt
  have hL4 := actual_whiskerLeft_cell Y (wireListWord Y [true]) hC
  have hL3 := (EActY).comp_mem (actual_assocHom_cell Y (wireListWord Y [true]) (blockWord Y false)
    (blockWord Y true)) hL4
  have hL2a := actual_whiskerRight_cell Y (blockWord Y true) hPf
  have hL2 := (EActY).comp_mem hL2a hL3
  have hL2' := (EActY).comp_mem (actual_assocInv_cell Y (blockWord Y false)
    (wireListWord Y [true]) (blockWord Y true)) hL2
  have hL := (EActY).comp_mem hL1 hL2'
  have L4 := (heq_realNat_assocHom' Y N R' X E hK hO hL4 hL3).trans
    ((heq_realNat_whiskerLeft' Y N R' X E hK hO (wireListWord Y [true]) hC hL4).trans
      (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO true))
        (HEq.rfl (a := cellCross Y N R' X E hK hO false true))))
  have L2a := (heq_realNat_whiskerRight' Y N R' X E hK hO hPf (blockWord Y true) hL2a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_cellBlockPass Y N R' X E hK hO false true)
      (HEq.rfl (a := cellBlockE Y N R' X E hK hO true)))
  have L2 := (heq_realNat_assocInv' Y N R' X E hK hO hL2 hL2').trans
    ((heq_of_eq (ocomp_realNat Y N R' X E hK hO hL2a hL3).symm).trans (RecordDatum.heq_ocomp rfl rfl rfl L4 L2a))
  have L1 := (heq_realNat_whiskerLeft' Y N R' X E hK hO (blockWord Y false) hPt hL1).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := cellBlockE Y N R' X E hK hO false))
      (heq_cellBlockPass Y N R' X E hK hO true true))
  have L := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hL1 hL2').symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl L2 L1)
  -- the right side: α⁻¹ ≫ (κ ▷ P) ≫ α ≫ (A_t ◁ r_f) ≫ α⁻¹ ≫ (r_t ▷ A_f) ≫ α
  have hR6 := actual_whiskerRight_cell Y (blockWord Y false) hPt
  have hR6' := (EActY).comp_mem hR6 (actual_assocHom_cell Y (wireListWord Y [true]) (blockWord Y true)
    (blockWord Y false))
  have hR5 := (EActY).comp_mem (actual_assocInv_cell Y (blockWord Y true)
    (wireListWord Y [true]) (blockWord Y false)) hR6'
  have hR4a := actual_whiskerLeft_cell Y (blockWord Y true) hPf
  have hR4 := (EActY).comp_mem hR4a hR5
  have hR3 := (EActY).comp_mem (actual_assocHom_cell Y (blockWord Y true) (blockWord Y false)
    (wireListWord Y [true])) hR4
  have hR2a := actual_whiskerRight_cell Y (wireListWord Y [true]) hC
  have hR2 := (EActY).comp_mem hR2a hR3
  have hR := (EActY).comp_mem (actual_assocInv_cell Y (blockWord Y false)
    (blockWord Y true) (wireListWord Y [true])) hR2
  have R6 := (heq_realNat_comp_assocHom Y N R' X E hK hO hR6 hR6').trans
    ((heq_realNat_whiskerRight' Y N R' X E hK hO hPt (blockWord Y false) hR6).trans
      (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_cellBlockPass Y N R' X E hK hO true true)
        (HEq.rfl (a := cellBlockE Y N R' X E hK hO false))))
  have R5 := (heq_realNat_assocInv' Y N R' X E hK hO hR6' hR5).trans R6
  have R4a := (heq_realNat_whiskerLeft' Y N R' X E hK hO (blockWord Y true) hPf hR4a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := cellBlockE Y N R' X E hK hO true))
      (heq_cellBlockPass Y N R' X E hK hO false true))
  have R4 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hR4a hR5).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R5 R4a)
  have R3 := (heq_realNat_assocHom' Y N R' X E hK hO hR4 hR3).trans R4
  have R2a := (heq_realNat_whiskerRight' Y N R' X E hK hO hC (wireListWord Y [true]) hR2a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := cellCross Y N R' X E hK hO false true))
      (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO true)))
  have R2 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hR2a hR3).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R3 R2a)
  have R := (heq_realNat_assocInv' Y N R' X E hK hO hR2 hR).trans R2
  have eq1 := realNat_of_eq Y N R' X E hK hO nat hL hR
  exact eq_of_heq (L.symm.trans ((heq_of_eq eq1).trans R))

set_option maxHeartbeats 1700000 in
include hcup hpiv in
/-- **The braid law of the turned actions at the base of the cell** (Section 15): the cable of the
readings of the passages of the two lifts through `d` is natural for the reading `κ` of the realized passage of the
strand `false` through the word of `true` (the law `hκP` of `oLeftModLaw_base_of_charts_cross`). -/
theorem cellTurned_braid_d (hNS : ∀ b, CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hNB : ∀ b, CellNatural Y N R' X E (blockPassMap Y b true))
    (hNX : CellNatural Y N R' X E ((StrandY false).pass (blockWord Y true))) :
    (α_ BW BW PdW).inv ≫ (RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO false true) ▷ PdW) ≫
        (α_ BW BW PdW).hom ≫ (BW ◁ RecordDatum.wordRd (lawsb) (bentPassD₀ Y N R' X E hK hO false)) ≫
        (α_ BW PdW BW).inv ≫ (RecordDatum.wordRd (lawsb) (bentPassD₀ Y N R' X E hK hO true) ▷ BW) ≫
        (α_ PdW BW BW).hom =
      (BW ◁ RecordDatum.wordRd (lawsb) (bentPassD₀ Y N R' X E hK hO true)) ≫ (α_ BW PdW BW).inv ≫
        (RecordDatum.wordRd (lawsb) (bentPassD₀ Y N R' X E hK hO false) ▷ BW) ≫ (α_ PdW BW BW).hom ≫
        (PdW ◁ RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO false true)) := by
  have hC := cellStrand_pass_actual Y false (blockWord Y true)
  have hk := obimod_realNat Y N R' X E hK hO hC hNX
  have hE : ∀ b, (Rn).OBimod (RLaws) (cellBlockE Y N R' X E hK hO b) := fun b =>
    obimod_realNat Y N R' X E hK hO (g := 𝟙 (blockWord Y b)) ((EActY).id_mem _) (hNS b)
  have kin : RecordDatum.ocomp (RLaws) (cellCross Y N R' X E hK hO false true)
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO false) (cellBlockE Y N R' X E hK hO true)) =
        cellCross Y N R' X E hK hO false true :=
    eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl (RecordDatum.heq_ocast _ _ _).symm HEq.rfl).trans
      (heq_realNat_absorb_in Y N R' X E hK hO ((StrandY false).pass (blockWord Y true)) hC))
  have kout : RecordDatum.ocomp (RLaws)
      (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO true) (cellBlockE Y N R' X E hK hO false))
        (cellCross Y N R' X E hK hO false true) = cellCross Y N R' X E hK hO false true :=
    eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl HEq.rfl (RecordDatum.heq_ocast _ _ _).symm).trans
      (heq_realNat_absorb_out Y N R' X E hK hO ((StrandY false).pass (blockWord Y true)) hC))
  have e := ResolvedChargedData.bend_braid_reading_of_oid X E false (d := cw true)
    (obimod_cellBlockPass Y N R' X E hK hO true true (hNB true))
    (obimod_cellBlockPass Y N R' X E hK hO false true (hNB false)) hk (hE true) (hE false)
    (liftCable_absorb_left Y N R' X E hK hO false [true]) (liftCable_absorb_right Y N R' X E hK hO false [true])
    (cellBlockE_idem Y N R' X E hK hO true) kin kout (cellBraid_d_record Y N R' X E hK hO)
  exact e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
