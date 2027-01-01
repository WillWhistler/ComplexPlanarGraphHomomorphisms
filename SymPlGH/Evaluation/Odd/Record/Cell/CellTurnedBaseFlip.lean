module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossedHostBase
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftVacSelfMulFlip
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The product law of the turned actions at the base of the cell (Lemma 15.16)

Lemma 15.16 (each vacuum passes its product as the cable of its two inputs, naturally for the
COPY).

* `RNatCell.cellVac_mulFlip_word`, `RNatCell.cellVac_mulY_flip`: the product of the vacuum algebra `b`, and its
  unscaled product, pass every word (the letter `d`) as the cable of their two inputs;
* `RNatCell.cellBlockSelfMul_flip_d`: **the self-passage of the vacuum `b` followed by its unscaled product passes `d`
  as the cable of its two inputs**, the self-passage by the braid relation of the strand `b` with itself;
* `RNatCell.cellBlockSelfMul_flip_record`, `RNatCell.cellTurned_mulFlip_d`: its realization and reading, the law
  `hp_b` of `oLeftModLaw_base_of_charts_cross`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **A product passing `T` as the cable of its inputs, divided by an invertible scalar, still does.** -/
theorem DetectorPassage.mulFlip_of_smul {X : DetectorPassage d} {m m' : X.obj ⊗ X.obj ⟶ X.obj} {T : C} {k k' : ℂ}
    (h : X.MulFlip m' T) (hm : m' = k • m) (hk : k' * k = 1) : X.MulFlip m T := by
  unfold DetectorPassage.MulFlip at *
  rw [hm, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul] at h
  have h2 := congrArg (fun t => k' • t) h
  simp only [smul_smul, hk, one_smul] at h2
  exact h2

end SymPlGH.Decision.Spaces.Pair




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
  Notation.PdW_PvW Notation.mulY


/-! ### The product of a block passes the letter `d` as the cable of its two inputs -/

/-- **The product of the vacuum algebra `b` passes every word as the cable of its two inputs** (Lemma 15.16). -/
theorem cellVac_mulFlip_word (b : Bool) (T : Detectors.Alpha.AWords (LObjY)) :
    (StrandY b).MulFlip ((VacY) b).alg.mul T := by
  induction T with
  | of l =>
    exact ((VacY) b).flipMul (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract)
      (fun k => ((URealY) k).unit_retract) (FixY) (HutY) Y.vacLaw l
  | unit => exact DetectorPassage.mulFlip_unit _ _
  | tensor A B hA hB => exact DetectorPassage.MulFlip.tensor hA hB

/-- **The unscaled product of the vacuum `b` passes `d` as the cable of its two inputs**: the product of the vacuum
algebra is `k` times it, with `k k' = 1`. -/
theorem cellVac_mulY_flip (b : Bool) :
    ((mulY b) ▷ wireListWord Y [true]) ≫ (StrandY b).pass (wireListWord Y [true]) =
      DetectorPassage.cablePass (StrandY b) (StrandY b) (wireListWord Y [true]) ≫ (wireListWord Y [true] ◁ mulY b) := by
  have hk' : RangeClosure.k' ((VacY) b).s * RangeClosure.k ((VacY) b).s = 1 :=
    (mul_comm _ _).trans (RangeClosure.k_mul_k' ((VacY) b).closure)
  have hm : ((VacY) b).alg.mul = RangeClosure.k ((VacY) b).s • mulY b := Detectors.Alpha.LiftVacuum.alg_mul _
  have h : (StrandY b).MulFlip (mulY b) (wireListWord Y [true]) :=
    DetectorPassage.mulFlip_of_smul (cellVac_mulFlip_word Y b (wireListWord Y [true])) hm hk'
  exact h

/-- **The self-passage of the vacuum `b` followed by its unscaled product passes `d` as the cable of its two inputs**
(Lemma 15.16): the product passes by `cellVac_mulY_flip`, the self-passage by the braid relation of the
strand `b` with itself. -/
theorem cellBlockSelfMul_flip_d (b : Bool) :
    (cellHostBlockSelfMul Y b ▷ wireListWord Y [true]) ≫ (StrandY b).pass (wireListWord Y [true]) =
      (α_ (blockWord Y b) (blockWord Y b) (wireListWord Y [true])).hom ≫
        ((blockWord Y b ◁ (StrandY b).pass (wireListWord Y [true])) ≫
          ((α_ (blockWord Y b) (wireListWord Y [true]) (blockWord Y b)).inv ≫
            (((StrandY b).pass (wireListWord Y [true]) ▷ blockWord Y b) ≫
              ((α_ (wireListWord Y [true]) (blockWord Y b) (blockWord Y b)).hom ≫
                (wireListWord Y [true] ◁ cellHostBlockSelfMul Y b))))) := by
  have h := DetectorPassage.mulFlip_selfCross (X := StrandY b) (m := mulY b) (T := wireListWord Y [true])
    (cellVac_mulY_flip Y b)
    (Detectors.Alpha.liftStrand_braid (D := ExtCY) (S := (ExtCY).side) (side := id)
      (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
      (FixY) (HutY) Y.vacLaw b b (wireListWord Y [true]))
  unfold DetectorPassage.MulFlip DetectorPassage.cablePass at h
  simp only [Category.assoc] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- **The realization of the product flip of the block `b` through `d`** (Lemmas 15.16 and 15.17): with the realized
projections of the block words beside the passages. -/
theorem cellBlockSelfMul_flip_record (b : Bool) (hM : (cellHostBlockSelfMul Y b).hom ∈ (EActY).actual) :
    RecordDatum.ocomp (RLaws) (cellBlockPass Y N R' X E hK hO b true)
        (RecordDatum.otensor (RLaws) (RN (cellHostBlockSelfMul Y b) hM) (RecordDatum.oid (RLaws) [cw true]) :
          (Rn).OMap ((bwl ++ bwl) ++ [cw true]) (bwl ++ [cw true])) =
      RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [cw true]) (RN (cellHostBlockSelfMul Y b) hM) :
          (Rn).OMap ([cw true] ++ (bwl ++ bwl)) ([cw true] ++ bwl))
        (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (cellBlockPass Y N R' X E hK hO b true) (cellBlockE Y N R' X E hK hO b) :
            (Rn).OMap ((bwl ++ [cw true]) ++ bwl) (([cw true] ++ bwl) ++ bwl))
          (RecordDatum.otensor (RLaws) (cellBlockE Y N R' X E hK hO b) (cellBlockPass Y N R' X E hK hO b true) :
            (Rn).OMap (bwl ++ (bwl ++ [cw true])) (bwl ++ ([cw true] ++ bwl)))) := by
  have hr := cellStrand_pass_actual Y b (wireListWord Y [true])
  have nat := cellBlockSelfMul_flip_d Y b
  have hW := actual_whiskerRight_cell Y (wireListWord Y [true]) hM
  have L := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hW hr).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl (heq_cellBlockPass Y N R' X E hK hO b true)
      ((heq_realNat_whiskerRight' Y N R' X E hK hO hM (wireListWord Y [true]) hW).trans
        (RecordDatum.heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO true)))))
  have h4 := actual_whiskerLeft_cell Y (wireListWord Y [true]) hM
  have h4' := (EActY).comp_mem (actual_assocHom_cell Y (wireListWord Y [true]) (blockWord Y b) (blockWord Y b)) h4
  have h3a := actual_whiskerRight_cell Y (blockWord Y b) hr
  have h3 := (EActY).comp_mem h3a h4'
  have h2 := (EActY).comp_mem (actual_assocInv_cell Y (blockWord Y b)
    (wireListWord Y [true]) (blockWord Y b)) h3
  have h1a := actual_whiskerLeft_cell Y (blockWord Y b) hr
  have h1 := (EActY).comp_mem h1a h2
  have h0 := (EActY).comp_mem (actual_assocHom_cell Y (blockWord Y b) (blockWord Y b) (wireListWord Y [true])) h1
  have R4 := (heq_realNat_assocHom' Y N R' X E hK hO h4 h4').trans
    ((heq_realNat_whiskerLeft' Y N R' X E hK hO (wireListWord Y [true]) hM h4).trans
      (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO true)) HEq.rfl))
  have R3a := (heq_realNat_whiskerRight' Y N R' X E hK hO hr (blockWord Y b) h3a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_cellBlockPass Y N R' X E hK hO b true)
      (HEq.rfl (a := cellBlockE Y N R' X E hK hO b)))
  have R3 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO h3a h4').symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R4 R3a)
  have R2 := (heq_realNat_assocInv' Y N R' X E hK hO h3 h2).trans R3
  have R1a := (heq_realNat_whiskerLeft' Y N R' X E hK hO (blockWord Y b) hr h1a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := cellBlockE Y N R' X E hK hO b))
      (heq_cellBlockPass Y N R' X E hK hO b true))
  have R1 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO h1a h2).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R2 R1a)
  have R0 := (heq_realNat_assocHom' Y N R' X E hK hO h1 h0).trans R1
  have eq1 := realNat_of_eq Y N R' X E hK hO nat ((EActY).comp_mem hW hr) h0
  exact (eq_of_heq (L.symm.trans ((heq_of_eq eq1).trans R0))).trans (RecordDatum.ocomp_assoc (RLaws) _ _ _).symm

set_option maxHeartbeats 900000 in
/-- **The product law of the turned actions at the base of the cell** (Lemma 15.16): the reading of the
realized self-passage of the block `b` followed by its unscaled product passes `d` as the cable of the readings of
the passages (the law `hp_b` of `oLeftModLaw_base_of_charts_cross`, for `τ_b ≫ m_b` the reading of the realized
`cellHostBlockSelfMul b`). -/
theorem cellTurned_mulFlip_d (b : Bool) (hM : (cellHostBlockSelfMul Y b).hom ∈ (EActY).actual)
    (hNM : CellNatural Y N R' X E (cellHostBlockSelfMul Y b)) (hNS : CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hNB : CellNatural Y N R' X E (blockPassMap Y b true)) :
    (RecordDatum.wordRd (lawsb) (RN (cellHostBlockSelfMul Y b) hM) ▷ PdW) ≫
        RecordDatum.wordRd (lawsb) (bentPassD₀ Y N R' X E hK hO b) =
      (α_ BW BW PdW).hom ≫ (BW ◁ RecordDatum.wordRd (lawsb) (bentPassD₀ Y N R' X E hK hO b)) ≫ (α_ BW PdW BW).inv ≫
        (RecordDatum.wordRd (lawsb) (bentPassD₀ Y N R' X E hK hO b) ▷ BW) ≫ (α_ PdW BW BW).hom ≫
        (PdW ◁ RecordDatum.wordRd (lawsb) (RN (cellHostBlockSelfMul Y b) hM)) := by
  have hMb := obimod_realNat Y N R' X E hK hO hM hNM
  have hE := obimod_realNat Y N R' X E hK hO (g := 𝟙 (blockWord Y b)) ((EActY).id_mem _) hNS
  have e := ResolvedChargedData.bend_mulFlip_reading_of_oid X E false (d := cw true)
    (obimod_cellBlockPass Y N R' X E hK hO b true hNB) hMb hE (liftCable_absorb_left Y N R' X E hK hO b [true])
    (liftCable_absorb_right Y N R' X E hK hO b [true]) (cellBlockSelfMul_flip_record Y N R' X E hK hO b hM)
  exact e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
