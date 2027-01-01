module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedBaseFlip
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedBaseReadingsReturn
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The return laws of the turned right actions at the base of the cell (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17 and Section 15 (the opposite action and the right trace: the
turned right action returns the block over the letter).

At the bent datum of the cell, for the realized returns of the lifts over `dᵛ = Wᵛ`:

* `RNatCell.cellBlockSelfMul_return_dv`, `RNatCell.cellStrand_braid_dv`: on the words over the alphabet, **the product
  of a block passes back over `dᵛ` as the cable of its returns**, the inverse of its product flip, and **the returns
  of the two lifts satisfy the braid relation with `κ`**, the adjoint of the braid relation of their passages;
* `RNatCell.cellBlockSelfMul_return_record`, `RNatCell.cellBraid_dv_record`: their realizations;
* `RNatCell.cellTurned_mulFlip_dv`, `RNatCell.cellTurned_braid_dv`: their readings, the laws `hp_b` and `hσP` of
  `oRightModLaw_base_of_charts_cross`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The adjoint of the cable identity of a natural map between products** (`natural_tensor_cable`), with the
adjoints of the passages of the detector through the outer factors named. -/
theorem natural_tensor_cable_adjoint (Xq : DetectorPassage d) {U V U' V' : C} (f : U ⊗ V ⟶ U' ⊗ V')
    (h : Xq.Natural f) {g₁ : V' ⊗ Xq.obj ⟶ Xq.obj ⊗ V'} {g₂ : U ⊗ Xq.obj ⟶ Xq.obj ⊗ U}
    (hg₁ : d.adjoint (Xq.pass V') = g₁) (hg₂ : d.adjoint (Xq.pass U) = g₂) :
    (U' ◁ g₁) ≫ ((α_ U' Xq.obj V').inv ≫ ((d.adjoint (Xq.pass U') ▷ V') ≫ ((α_ Xq.obj U' V').hom ≫
        (Xq.obj ◁ d.adjoint f)))) =
      (α_ U' V' Xq.obj).inv ≫ ((d.adjoint f ▷ Xq.obj) ≫ ((α_ U V Xq.obj).hom ≫ ((U ◁ d.adjoint (Xq.pass V)) ≫
        ((α_ U Xq.obj V).inv ≫ ((g₂ ▷ V) ≫ (α_ Xq.obj U V).hom))))) := by
  have h1 := congrArg d.adjoint (natural_tensor_cable Xq f h)
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    DetectorPassage.adjoint_associator_inv, Category.assoc, hg₁, hg₂] at h1
  exact h1

/-- **A product passing `T` as the cable of the passages passes back over `T` as the cable of the returns**, the
passages being unitary. -/
theorem return_of_flip_cable (Xp : DetectorPassage d) {T : C} (M : Xp.obj ⊗ Xp.obj ⟶ Xp.obj)
    (L : (M ▷ T) ≫ Xp.pass T = (α_ Xp.obj Xp.obj T).hom ≫ ((Xp.obj ◁ Xp.pass T) ≫ ((α_ Xp.obj T Xp.obj).inv ≫
      ((Xp.pass T ▷ Xp.obj) ≫ ((α_ T Xp.obj Xp.obj).hom ≫ (T ◁ M)))))) :
    (T ◁ M) ≫ d.adjoint (Xp.pass T) = (α_ T Xp.obj Xp.obj).inv ≫ ((d.adjoint (Xp.pass T) ▷ Xp.obj) ≫
      ((α_ Xp.obj T Xp.obj).hom ≫ ((Xp.obj ◁ d.adjoint (Xp.pass T)) ≫ ((α_ Xp.obj Xp.obj T).inv ≫ (M ▷ T))))) := by
  have hCC : (α_ T Xp.obj Xp.obj).inv ≫ (d.adjoint (Xp.pass T) ▷ Xp.obj) ≫ (α_ Xp.obj T Xp.obj).hom ≫
      (Xp.obj ◁ d.adjoint (Xp.pass T)) ≫ (α_ Xp.obj Xp.obj T).inv ≫ (α_ Xp.obj Xp.obj T).hom ≫
      (Xp.obj ◁ Xp.pass T) ≫ (α_ Xp.obj T Xp.obj).inv ≫ (Xp.pass T ▷ Xp.obj) ≫ (α_ T Xp.obj Xp.obj).hom = 𝟙 _ := by
    rw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Xp.unitary,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, Xp.unitary, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  calc (T ◁ M) ≫ d.adjoint (Xp.pass T)
      = ((α_ T Xp.obj Xp.obj).inv ≫ (d.adjoint (Xp.pass T) ▷ Xp.obj) ≫ (α_ Xp.obj T Xp.obj).hom ≫
          (Xp.obj ◁ d.adjoint (Xp.pass T)) ≫ (α_ Xp.obj Xp.obj T).inv ≫ (α_ Xp.obj Xp.obj T).hom ≫
          (Xp.obj ◁ Xp.pass T) ≫ (α_ Xp.obj T Xp.obj).inv ≫ (Xp.pass T ▷ Xp.obj) ≫ (α_ T Xp.obj Xp.obj).hom) ≫
          (T ◁ M) ≫ d.adjoint (Xp.pass T) := by
        rw [hCC, Category.id_comp]
    _ = (α_ T Xp.obj Xp.obj).inv ≫ (d.adjoint (Xp.pass T) ▷ Xp.obj) ≫ (α_ Xp.obj T Xp.obj).hom ≫
          (Xp.obj ◁ d.adjoint (Xp.pass T)) ≫ (α_ Xp.obj Xp.obj T).inv ≫ (((M ▷ T) ≫ Xp.pass T) ≫
            d.adjoint (Xp.pass T)) := by
        rw [L]
        simp only [Category.assoc]
    _ = _ := by
        rw [Category.assoc, Xp.unitary' T, Category.comp_id]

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
  Notation.PdW_PvW Notation.mulY


/-! ### The returns over `dᵛ` -/

open scoped Notation.Pf_adjA

/-- **The unscaled product of the vacuum `b` passes `dᵛ` as the cable of its two inputs.** -/
theorem cellVac_mulY_flip_dv (b : Bool) :
    ((mulY b) ▷ Pf) ≫ (StrandY b).pass Pf =
      DetectorPassage.cablePass (StrandY b) (StrandY b) Pf ≫ (Pf ◁ mulY b) := by
  have hk' : RangeClosure.k' ((VacY) b).s * RangeClosure.k ((VacY) b).s = 1 :=
    (mul_comm _ _).trans (RangeClosure.k_mul_k' ((VacY) b).closure)
  have hm : ((VacY) b).alg.mul = RangeClosure.k ((VacY) b).s • mulY b := Detectors.Alpha.LiftVacuum.alg_mul _
  have h : (StrandY b).MulFlip (mulY b) Pf :=
    DetectorPassage.mulFlip_of_smul (cellVac_mulFlip_word Y b Pf) hm hk'
  exact h

/-- **The self-passage of the vacuum `b` followed by its unscaled product passes `dᵛ` as the cable of its inputs.** -/
theorem cellBlockSelfMul_flip_dv (b : Bool) :
    (((StrandY b).pass (StrandY b).obj ≫ mulY b) ▷ Pf) ≫ (StrandY b).pass Pf =
      (α_ (StrandY b).obj (StrandY b).obj Pf).hom ≫ (((StrandY b).obj ◁ (StrandY b).pass Pf) ≫
        ((α_ (StrandY b).obj Pf (StrandY b).obj).inv ≫ (((StrandY b).pass Pf ▷ (StrandY b).obj) ≫
          ((α_ Pf (StrandY b).obj (StrandY b).obj).hom ≫ (Pf ◁ ((StrandY b).pass (StrandY b).obj ≫ mulY b)))))) := by
  have h := DetectorPassage.mulFlip_selfCross (X := StrandY b) (m := mulY b) (T := Pf) (cellVac_mulY_flip_dv Y b)
    (Detectors.Alpha.liftStrand_braid (D := ExtCY) (S := (ExtCY).side) (side := id)
      (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
      (FixY) (HutY) Y.vacLaw b b Pf)
  unfold DetectorPassage.MulFlip DetectorPassage.cablePass at h
  simp only [Category.assoc] at h
  exact h

set_option hygiene false in
local notation "SO" b:max => (StrandY b).obj

set_option hygiene false in
local notation "rP" b:max => (StrandY b).pass Pf

set_option hygiene false in
local notation "vP" b:max => adjA ((StrandY b).pass Pf)

set_option hygiene false in
local notation "Mb" b:max => ((StrandY b).pass (StrandY b).obj ≫ mulY b)

/-- **The product of the block `b` passes back over `dᵛ` as the cable of its returns** (Lemmas 15.16 and 15.17), on
the words over the alphabet: the inverse of the product flip, the passages being unitary. -/
theorem cellBlockSelfMul_return_dv (b : Bool) :
    (Pf ◁ cellHostBlockSelfMul Y b) ≫ vP b =
      (α_ Pf (blockWord Y b) (blockWord Y b)).inv ≫ ((vP b ▷ blockWord Y b) ≫
        ((α_ (blockWord Y b) Pf (blockWord Y b)).hom ≫ ((blockWord Y b ◁ vP b) ≫
          ((α_ (blockWord Y b) (blockWord Y b) Pf).inv ≫ (cellHostBlockSelfMul Y b ▷ Pf))))) :=
  Chains.return_of_flip_cable (StrandY b) (Mb b) (cellBlockSelfMul_flip_dv Y b)

/-- **The braid relation of the returns of the two lifts over `dᵛ`** (Section 15), on the words over the alphabet:
the adjoint of the braid relation of the passages of `false` and `true` through `dᵛ`, the adjoint of the passage of
the strand `true` through the word of `false` being that of `false` through the word of `true`. -/
theorem cellStrand_braid_dv :
    (Pf ◁ (StrandY false).pass (blockWord Y true)) ≫ ((α_ Pf (blockWord Y true) (blockWord Y false)).inv ≫
        ((vP true ▷ blockWord Y false) ≫ ((α_ (blockWord Y true) Pf (blockWord Y false)).hom ≫
          (blockWord Y true ◁ vP false)))) =
      (α_ Pf (blockWord Y false) (blockWord Y true)).inv ≫ ((vP false ▷ blockWord Y true) ≫
        ((α_ (blockWord Y false) Pf (blockWord Y true)).hom ≫ ((blockWord Y false ◁ vP true) ≫
          ((α_ (blockWord Y false) (blockWord Y true) Pf).inv ≫
            (((StrandY false).pass (blockWord Y true) ▷ Pf) ≫
              (α_ (blockWord Y true) (blockWord Y false) Pf).hom))))) :=
  Chains.natural_tensor_cable_adjoint (StrandY true) ((StrandY false).pass Pf)
    (Detectors.Alpha.liftStrand_braid (D := ExtCY) (S := (ExtCY).side) (side := id)
      (fun k => ((URealY) k).toReal) (fun k => ((URealY) k).retract) (LiftsY) (fun k => ((URealY) k).unit_retract)
      (FixY) (HutY) Y.vacLaw true false Pf)
    (cellStrand_adjoint_swap Y true false) (cellStrand_adjoint_swap Y true false)

set_option hygiene false in
local notation "dvl" => [(Rn).dual (cw true)]

set_option hygiene false in
local notation "EB" b:max => cellBlockE Y N R' X E hK hO b

set_option hygiene false in
local notation "VB" b:max => RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO b false)

set_option maxHeartbeats 1600000 in
/-- **The realization of the return of the product of the block `b` over `dᵛ`** (Lemmas 15.16 and 15.17), with the
realized projections of the block word beside the returns. -/
theorem cellBlockSelfMul_return_record (b : Bool) (hM : (cellHostBlockSelfMul Y b).hom ∈ (EActY).actual) :
    RecordDatum.ocomp (RLaws) (VB b)
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) dvl) (RN (cellHostBlockSelfMul Y b) hM) :
          (Rn).OMap (dvl ++ (bwl ++ bwl)) (dvl ++ bwl)) =
      RecordDatum.ocomp (RLaws)
        (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (RN (cellHostBlockSelfMul Y b) hM) (RecordDatum.oid (RLaws) dvl) :
            (Rn).OMap ((bwl ++ bwl) ++ dvl) (bwl ++ dvl))
          (RecordDatum.otensor (RLaws) (EB b) (VB b) : (Rn).OMap (bwl ++ (dvl ++ bwl)) (bwl ++ (bwl ++ dvl))))
        (RecordDatum.otensor (RLaws) (VB b) (EB b) : (Rn).OMap ((dvl ++ bwl) ++ bwl) ((bwl ++ dvl) ++ bwl)) := by
  have hv := (EActY).adjoint_mem (cellStrand_pass_actual Y b Pf)
  have hP := heq_cellBlockRet Y N R' X E hK hO b false
  have nat := cellBlockSelfMul_return_dv Y b
  have hW := actual_whiskerLeft_cell Y Pf hM
  have L := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hW hv).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl hP ((heq_realNat_whiskerLeft' Y N R' X E hK hO Pf hM hW).trans
      (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO false)) HEq.rfl)))
  have h5 := actual_whiskerRight_cell Y Pf hM
  have h4 := (EActY).comp_mem (actual_assocInv_cell Y (blockWord Y b) (blockWord Y b) Pf) h5
  have h3a := actual_whiskerLeft_cell Y (blockWord Y b) hv
  have h3 := (EActY).comp_mem h3a h4
  have h2 := (EActY).comp_mem (actual_assocHom_cell Y (blockWord Y b) Pf (blockWord Y b)) h3
  have h1a := actual_whiskerRight_cell Y (blockWord Y b) hv
  have h1 := (EActY).comp_mem h1a h2
  have h0 := (EActY).comp_mem (actual_assocInv_cell Y Pf (blockWord Y b) (blockWord Y b)) h1
  have R4 := (heq_realNat_assocInv' Y N R' X E hK hO h5 h4).trans
    ((heq_realNat_whiskerRight' Y N R' X E hK hO hM Pf h5).trans
      (RecordDatum.heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO false))))
  have R3a := (heq_realNat_whiskerLeft' Y N R' X E hK hO (blockWord Y b) hv h3a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := EB b)) hP)
  have R3 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO h3a h4).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R4 R3a)
  have R2 := (heq_realNat_assocHom' Y N R' X E hK hO h3 h2).trans R3
  have R1a := (heq_realNat_whiskerRight' Y N R' X E hK hO hv (blockWord Y b) h1a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl hP (HEq.rfl (a := EB b)))
  have R1 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO h1a h2).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R2 R1a)
  have R0 := (heq_realNat_assocInv' Y N R' X E hK hO h1 h0).trans R1
  have eq1 := realNat_of_eq Y N R' X E hK hO nat ((EActY).comp_mem hW hv) h0
  exact eq_of_heq (L.symm.trans ((heq_of_eq eq1).trans R0))

set_option maxHeartbeats 1600000 in
/-- **The realization of the braid relation of the returns over `dᵛ`** (Section 15), with the realized
projections of the block words beside the returns. -/
theorem cellBraid_dv_record :
    RecordDatum.ocomp (RLaws)
        (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (EB true) (VB false) : (Rn).OMap (bwl ++ (dvl ++ bwl)) (bwl ++ (bwl ++ dvl)))
          (RecordDatum.otensor (RLaws) (VB true) (EB false) : (Rn).OMap ((dvl ++ bwl) ++ bwl) ((bwl ++ dvl) ++ bwl)))
        (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) dvl) (cellCross Y N R' X E hK hO false true) :
          (Rn).OMap (dvl ++ (bwl ++ bwl)) (dvl ++ (bwl ++ bwl))) =
      RecordDatum.ocomp (RLaws)
        (RecordDatum.ocomp (RLaws)
          (RecordDatum.otensor (RLaws) (cellCross Y N R' X E hK hO false true) (RecordDatum.oid (RLaws) dvl) :
            (Rn).OMap ((bwl ++ bwl) ++ dvl) ((bwl ++ bwl) ++ dvl))
          (RecordDatum.otensor (RLaws) (EB false) (VB true) : (Rn).OMap (bwl ++ (dvl ++ bwl)) (bwl ++ (bwl ++ dvl))))
        (RecordDatum.otensor (RLaws) (VB false) (EB true) : (Rn).OMap ((dvl ++ bwl) ++ bwl) ((bwl ++ dvl) ++ bwl)) := by
  have hk := cellStrand_pass_actual Y false (blockWord Y true)
  have hvt := (EActY).adjoint_mem (cellStrand_pass_actual Y true Pf)
  have hvf := (EActY).adjoint_mem (cellStrand_pass_actual Y false Pf)
  have hPt := heq_cellBlockRet Y N R' X E hK hO true false
  have hPf := heq_cellBlockRet Y N R' X E hK hO false false
  have nat := cellStrand_braid_dv Y
  -- the left side
  have hL0 := actual_whiskerLeft_cell Y Pf hk
  have hL3 := actual_whiskerLeft_cell Y (blockWord Y true) hvf
  have hL2' := (EActY).comp_mem (actual_assocHom_cell Y (blockWord Y true) Pf (blockWord Y false)) hL3
  have hL2a := actual_whiskerRight_cell Y (blockWord Y false) hvt
  have hL2 := (EActY).comp_mem hL2a hL2'
  have hL1 := (EActY).comp_mem (actual_assocInv_cell Y Pf (blockWord Y true)
    (blockWord Y false)) hL2
  have hL := (EActY).comp_mem hL0 hL1
  have L3 := (heq_realNat_assocHom' Y N R' X E hK hO hL3 hL2').trans
    ((heq_realNat_whiskerLeft' Y N R' X E hK hO (blockWord Y true) hvf hL3).trans
      (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := EB true)) hPf))
  have L2a := (heq_realNat_whiskerRight' Y N R' X E hK hO hvt (blockWord Y false) hL2a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl hPt (HEq.rfl (a := EB false)))
  have L2 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hL2a hL2').symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl L3 L2a)
  have L1 := (heq_realNat_assocInv' Y N R' X E hK hO hL2 hL1).trans L2
  have L0 := (heq_realNat_whiskerLeft' Y N R' X E hK hO Pf hk hL0).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO false))
      (HEq.rfl (a := cellCross Y N R' X E hK hO false true)))
  have L := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hL0 hL1).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl L1 L0)
  -- the right side
  have hR6 := actual_whiskerRight_cell Y Pf hk
  have hR6' := (EActY).comp_mem hR6 (actual_assocHom_cell Y (blockWord Y true) (blockWord Y false) Pf)
  have hR5 := (EActY).comp_mem (actual_assocInv_cell Y (blockWord Y false)
    (blockWord Y true) Pf) hR6'
  have hR4a := actual_whiskerLeft_cell Y (blockWord Y false) hvt
  have hR4 := (EActY).comp_mem hR4a hR5
  have hR3 := (EActY).comp_mem (actual_assocHom_cell Y (blockWord Y false) Pf (blockWord Y true)) hR4
  have hR2a := actual_whiskerRight_cell Y (blockWord Y true) hvf
  have hR2 := (EActY).comp_mem hR2a hR3
  have hR := (EActY).comp_mem (actual_assocInv_cell Y Pf (blockWord Y false)
    (blockWord Y true)) hR2
  have R6 := (heq_realNat_comp_assocHom Y N R' X E hK hO hR6 hR6').trans
    ((heq_realNat_whiskerRight' Y N R' X E hK hO hk Pf hR6).trans
      (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := cellCross Y N R' X E hK hO false true))
        (heq_of_eq (realNat_id_wireSingle Y N R' X E hK hO false))))
  have R5 := (heq_realNat_assocInv' Y N R' X E hK hO hR6' hR5).trans R6
  have R4a := (heq_realNat_whiskerLeft' Y N R' X E hK hO (blockWord Y false) hvt hR4a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl (HEq.rfl (a := EB false)) hPt)
  have R4 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hR4a hR5).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R5 R4a)
  have R3 := (heq_realNat_assocHom' Y N R' X E hK hO hR4 hR3).trans R4
  have R2a := (heq_realNat_whiskerRight' Y N R' X E hK hO hvf (blockWord Y true) hR2a).trans
    (RecordDatum.heq_otensor rfl rfl rfl rfl hPf (HEq.rfl (a := EB true)))
  have R2 := (heq_of_eq (ocomp_realNat Y N R' X E hK hO hR2a hR3).symm).trans
    (RecordDatum.heq_ocomp rfl rfl rfl R3 R2a)
  have R := (heq_realNat_assocInv' Y N R' X E hK hO hR2 hR).trans R2
  have eq1 := realNat_of_eq Y N R' X E hK hO nat hL hR
  exact eq_of_heq (L.symm.trans ((heq_of_eq eq1).trans R))

/-- The realized return of the lift `x` over `dᵛ` absorbs the realized projection of the block word of `x` at its
input. -/
theorem cellRet_absorb_in (x : Bool) :
    RecordDatum.ocomp (RLaws) (VB x) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) dvl) (EB x)) = VB x := by
  have hPf := (EActY).adjoint_mem (cellStrand_pass_actual Y x Pf)
  have hP := heq_cellBlockRet Y N R' X E hK hO x false
  have hF := realNat_id_wireSingle Y N R' X E hK hO false
  exact eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl (hP.symm.trans (RecordDatum.heq_ocast _ _ _).symm)
    (RecordDatum.heq_otensor rfl rfl rfl rfl (heq_of_eq hF.symm) HEq.rfl)).trans
    ((heq_realNat_absorb_in Y N R' X E hK hO _ hPf).trans hP))

/-- The realized return of the lift `x` over `dᵛ` absorbs the realized projection of the block word of `x` at its
output. -/
theorem cellRet_absorb_out (x : Bool) :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (EB x) (RecordDatum.oid (RLaws) dvl)) (VB x) = VB x := by
  have hPf := (EActY).adjoint_mem (cellStrand_pass_actual Y x Pf)
  have hP := heq_cellBlockRet Y N R' X E hK hO x false
  have hF := realNat_id_wireSingle Y N R' X E hK hO false
  exact eq_of_heq ((RecordDatum.heq_ocomp rfl rfl rfl (RecordDatum.heq_otensor rfl rfl rfl rfl HEq.rfl
    (heq_of_eq hF.symm)) (hP.symm.trans (RecordDatum.heq_ocast _ _ _).symm)).trans
    ((heq_realNat_absorb_out Y N R' X E hK hO _ hPf).trans hP))

set_option maxHeartbeats 1100000 in
/-- **The product law of the turned right actions at the base of the cell** (Lemmas 15.16 and 15.17): the reading of
the realized `cellHostBlockSelfMul b` passes back over `dᵛ` as the cable of the readings of the returns (the law
`hp_b` of `oRightModLaw_base_of_charts_cross`). -/
theorem cellTurned_mulFlip_dv (b : Bool) (hM : (cellHostBlockSelfMul Y b).hom ∈ (EActY).actual)
    (hNM : CellNatural Y N R' X E (cellHostBlockSelfMul Y b)) (hNS : CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hNB : CellNatural Y N R' X E (blockPassMap Y b false)) :
    (PvW ◁ RecordDatum.wordRd (lawsb) (RN (cellHostBlockSelfMul Y b) hM)) ≫
        RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (bentPassDv₀ Y N R' X E hK hO b)) =
      (α_ PvW BW BW).inv ≫
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (bentPassDv₀ Y N R' X E hK hO b)) ▷ BW) ≫
        (α_ BW PvW BW).hom ≫
        (BW ◁ RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (bentPassDv₀ Y N R' X E hK hO b))) ≫
        (α_ BW BW PvW).inv ≫ (RecordDatum.wordRd (lawsb) (RN (cellHostBlockSelfMul Y b) hM) ▷ PvW) := by
  have hMb := obimod_realNat Y N R' X E hK hO hM hNM
  have hE := obimod_realNat Y N R' X E hK hO (g := 𝟙 (blockWord Y b)) ((EActY).id_mem _) hNS
  have hV := RecordDatum.obimod_oadj (RLaws) (obimod_cellBlockPass Y N R' X E hK hO b false hNB)
  have e := ResolvedChargedData.bend_mulFlipR_reading_of_oid X E false (d := cw true) hV hMb hE
    (cellRet_absorb_in Y N R' X E hK hO b) (cellRet_absorb_out Y N R' X E hK hO b)
    (cellBlockSelfMul_return_record Y N R' X E hK hO b hM)
  exact e

set_option maxHeartbeats 1700000 in
/-- **The braid law of the turned right actions at the base of the cell** (Section 15): the cable of the
readings of the returns of the two lifts over `dᵛ` is natural for the reading `σ = κ` of the realized passage of the
strand `false` through the word of `true` (the law `hσP` of `oRightModLaw_base_of_charts_cross`). -/
theorem cellTurned_braid_dv (hNS : ∀ b, CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hNB : ∀ b, CellNatural Y N R' X E (blockPassMap Y b false))
    (hNX : CellNatural Y N R' X E ((StrandY false).pass (blockWord Y true))) :
    (PvW ◁ RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO false true)) ≫ (α_ PvW BW BW).inv ≫
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (bentPassDv₀ Y N R' X E hK hO true)) ▷ BW) ≫
        (α_ BW PvW BW).hom ≫
        (BW ◁ RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (bentPassDv₀ Y N R' X E hK hO false))) ≫
        (α_ BW BW PvW).inv =
      (α_ PvW BW BW).inv ≫
        (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (bentPassDv₀ Y N R' X E hK hO false)) ▷ BW) ≫
        (α_ BW PvW BW).hom ≫
        (BW ◁ RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (bentPassDv₀ Y N R' X E hK hO true))) ≫
        (α_ BW BW PvW).inv ≫ (RecordDatum.wordRd (lawsb) (cellCross Y N R' X E hK hO false true) ▷ PvW) := by
  have hσ := obimod_realNat Y N R' X E hK hO (cellStrand_pass_actual Y false (blockWord Y true)) hNX
  have hE : ∀ b, (Rn).OBimod (RLaws) (EB b) := fun b =>
    obimod_realNat Y N R' X E hK hO (g := 𝟙 (blockWord Y b)) ((EActY).id_mem _) (hNS b)
  have hV : ∀ b, (Rn).OBimod (RLaws) (RecordDatum.oadj (RLaws) (cellBlockPass Y N R' X E hK hO b false)) := fun b =>
    RecordDatum.obimod_oadj (RLaws) (obimod_cellBlockPass Y N R' X E hK hO b false (hNB b))
  have e := ResolvedChargedData.bend_braidR_reading_of_oid X E false (d := cw true) (hV true) (hV false) hσ (hE true)
    (hE false) (cellRet_absorb_in Y N R' X E hK hO true) (cellRet_absorb_out Y N R' X E hK hO true)
    (cellRet_absorb_in Y N R' X E hK hO false) (cellRet_absorb_out Y N R' X E hK hO false)
    (cellBraid_dv_record Y N R' X E hK hO)
  exact e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
