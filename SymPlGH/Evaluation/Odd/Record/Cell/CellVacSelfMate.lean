module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartHchart
public import SymPlGH.Evaluation.Odd.Record.CompressedSnake
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealNatCrossed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartRecordStar
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSideMirror
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPlacement
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedWire
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The realized vacuum projection of a block is its own mate (Lemma 15.17)

Lemma 15.17 (snake, specialness and the norm of the unit make the cup of the vacuum symmetric, and the counit
tracial; standard bends: the contractions are ordinary positive traces; the realization at the record).

The vacuum `b` of the host is a special dagger Frobenius algebra over the alphabet of the cell, so its unscaled form
`F = μ₀ η₀^*` and the adjoint `F^*` satisfy the snake identity (`Structure.frobenius_form_snake`). The realization at
the record takes the inverse left unitor to the realized projection `e_b` (`RNatCell.realNat_leftUnitor_inv`), and, when
the realized form is the nested cap of the block word cut by `e_b` on both legs (`CellVacFormCap`), it takes the snake
identity to the snake identity of the nested pairing of the block compressed by `e_b`
(`RNatCell.cellVac_compressedSnake`). With standard and pivotal bends this makes `e_b` its own mate for the nested cap
(`RNatCell.cellVacSelfMate_of`, from `RecordDatum.OPairing.block_cap_selfMate`).
-/


noncomputable section
set_option autoImplicit false

open CategoryTheory MonoidalCategory

namespace SymPlGH.Evaluation.Odd.Structure

section FrobeniusSnake

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] {d : MonoidalDagger C}

/-- **The snake identity of the form of a special dagger Frobenius algebra**: for `F = μ η^*`,
`ρ⁻¹ (1 ⊗ F^*) α⁻¹ (F ⊗ 1) = λ⁻¹`. -/
theorem frobenius_form_snake (A : FrobeniusAlgebra d) :
    (ρ_ A.obj).inv ≫ ((𝟙 A.obj ⊗ₘ d.adjoint (A.mul ≫ d.adjoint A.unit)) ≫
      ((α_ A.obj A.obj A.obj).inv ≫ ((A.mul ≫ d.adjoint A.unit) ⊗ₘ 𝟙 A.obj))) = (λ_ A.obj).inv := by
  have hl : d.adjoint A.mul ≫ (d.adjoint A.unit ▷ A.obj) = (λ_ A.obj).inv := by
    have k := congrArg d.adjoint A.unit_mul
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_id, d.adjoint_whiskerRight] at k
    have hlam : d.adjoint (λ_ A.obj).inv = (λ_ A.obj).hom := by rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
    rw [hlam] at k
    calc d.adjoint A.mul ≫ (d.adjoint A.unit ▷ A.obj)
        = (d.adjoint A.mul ≫ (d.adjoint A.unit ▷ A.obj) ≫ (λ_ A.obj).hom) ≫ (λ_ A.obj).inv := by simp
      _ = (λ_ A.obj).inv := by rw [Category.assoc] at k; rw [k, Category.id_comp]
  have hr : (ρ_ A.obj).inv ≫ (A.obj ◁ A.unit) ≫ A.mul = 𝟙 A.obj := A.mul_unit
  rw [d.adjoint_comp, d.adjoint_adjoint, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc,
    reassoc_of% A.frobenius]
  calc _ = ((ρ_ A.obj).inv ≫ (A.obj ◁ A.unit) ≫ A.mul) ≫ (d.adjoint A.mul ≫ (d.adjoint A.unit ▷ A.obj)) := by
        simp only [Category.assoc]
    _ = _ := by rw [hr, hl, Category.id_comp]

end FrobeniusSnake

end SymPlGH.Evaluation.Odd.Structure

end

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
  Notation.sY Notation.dB Notation.AWY Notation.Rb_3 Notation.lawsb_3 Notation.Wl Notation.PBn Notation.CTY

set_option maxHeartbeats 600000 in
/-- **The realization of the inverse left unitor is the realization of the identity.** -/
theorem realNat_leftUnitor_inv (U : Detectors.Alpha.AWords (LObjY)) :
    realNat Y N R' X E hK hO (λ_ U).inv (ChainData.leftUnitor_inv_actual (act := EActY) _) =
      realNat Y N R' X E hK hO (𝟙 U) ((EActY).id_mem _) := by
  have e : (CTY) (λ_ U).inv = (CTY) (𝟙 U) := by
    have hr : (AlphY).realize (InducedCategory.Hom.hom (λ_ U).inv) = (AlphY).realize (InducedCategory.Hom.hom (𝟙 U)) :=
      (Detectors.Alpha.Realized.realize_leftUnitor_inv (AlphY) U).trans
        (Detectors.Alpha.Realized.realize_id (AlphY) U).symm
    unfold cellTransport
    rw [hr]
    rfl
  unfold realNat
  exact realMat_congr Y N R' X E hK hO e _ _

set_option hygiene false in
local notation "wB" => [cw true, (Rn).dual (cw true), cw true, (Rn).dual (cw true)]

variable (snake : (Rn).Snake) (b : Bool)

set_option hygiene false in
local notation "UB" => blockWord Y b

set_option hygiene false in
local notation "FB" => Y.cellVacForm₀ b

set_option maxHeartbeats 1600000 in
/-- **The realized snake identity of the vacuum compressed to the nested pairing of the block**
(Lemma 15.17): when the realized form of the vacuum is the nested cap of the block word cut by the realized projection
`e_b` on both legs, the compressed cap `F = cap (e_b ⊗ e_b)` and its adjoint satisfy `(F ⊗ e_b)(e_b ⊗ F^*) = e_b`. -/
theorem cellVac_compressedSnake (hcX : CellVacFormCap Y N R' X E hK hO snake b) :
    RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (List.append_assoc (wB)
        (wB) (wB)) rfl
      (RecordDatum.otensor (RLaws) (RecordDatum.ocomp (RLaws) (PBn).cap (RecordDatum.otensor (RLaws)
        (cellVacIdRec Y N R' X E hK hO b) (cellVacIdRec Y N R' X E hK hO b))) (cellVacIdRec Y N R' X E hK hO b)))
      (RecordDatum.ocast (Rn) (List.append_nil (wB)) rfl
        (RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO b) (RecordDatum.oadj (RLaws)
          (RecordDatum.ocomp (RLaws) (PBn).cap (RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO b)
            (cellVacIdRec Y N R' X E hK hO b)))))) =
      cellVacIdRec Y N R' X E hK hO b := by
  unfold CellVacFormCap at hcX
  have hF : (FB).hom ∈ (EActY).actual := cellVacForm₀_actual Y b
  have hFd : ((AWY).adjoint (FB)).hom ∈ (EActY).actual := (EActY).adjoint_mem hF
  have h1 : InducedCategory.Hom.hom (𝟙 (UB)) ∈ (EActY).actual := (EActY).id_mem _
  have hA : (𝟙 (UB) ⊗ₘ (AWY).adjoint (FB)).hom ∈ (EActY).actual := actual_tensorHom_cell Y h1 hFd
  have hB : ((FB) ⊗ₘ 𝟙 (UB)).hom ∈ (EActY).actual := actual_tensorHom_cell Y hF h1
  have hαB : ((α_ (UB) (UB) (UB)).inv ≫ ((FB) ⊗ₘ 𝟙 (UB))).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) hB
  have hT : ((𝟙 (UB) ⊗ₘ (AWY).adjoint (FB)) ≫ ((α_ (UB) (UB) (UB)).inv ≫ ((FB) ⊗ₘ 𝟙 (UB)))).hom ∈ (EActY).actual :=
    (EActY).comp_mem hA hαB
  have hρT : ((ρ_ (UB)).inv ≫ ((𝟙 (UB) ⊗ₘ (AWY).adjoint (FB)) ≫ ((α_ (UB) (UB) (UB)).inv ≫ ((FB) ⊗ₘ 𝟙 (UB))))).hom ∈
      (EActY).actual :=
    (EActY).comp_mem (actual_rightUnitorInv (EActY) _) hT
  -- the snake of the vacuum
  have hS : (ρ_ (UB)).inv ≫ ((𝟙 (UB) ⊗ₘ (AWY).adjoint (FB)) ≫ ((α_ (UB) (UB) (UB)).inv ≫ ((FB) ⊗ₘ 𝟙 (UB)))) =
      (λ_ (UB)).inv := by
    have k := frobenius_form_snake ((VacY) b).alg
    have h2 := Y.cellVacForm_eq b
    rw [← h2]
    kernel_exact k
  have e0 := (realNat_congr_hom Y N R' X E hK hO hS hρT (ChainData.leftUnitor_inv_actual (act := EActY) _)).trans
    (realNat_leftUnitor_inv Y N R' X E hK hO (UB))
  have e2 := heq_realNat_rightUnitor_inv_comp Y N R' X E hK hO hT hρT
  have e3 := (ocomp_realNat Y N R' X E hK hO hA hαB).symm
  have e4 := heq_realNat_assocInv Y N R' X E hK hO hB hαB
  have e5 := realNat_tensorHom Y N R' X E hK hO hF h1
  have e6 := realNat_tensorHom Y N R' X E hK hO h1 hFd
  have e7 := (oadj_realNat Y N R' X E hK hO hF hFd).symm
  have e8 : HEq (realNat Y N R' X E hK hO (FB) hF)
      (RecordDatum.ocomp (RLaws) (PBn).cap (RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO b)
        (cellVacIdRec Y N R' X E hK hO b))) := (RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq hcX)
  refine eq_of_heq ?_
  refine HEq.trans ?_ ((heq_of_eq e3).symm.trans (e2.symm.trans (heq_of_eq e0)))
  refine RecordDatum.heq_ocomp (by rw [← cellWord_tensor]; rfl) (by rw [← cellWord_tensor, ← cellWord_tensor]; rfl)
    rfl ?_ ?_
  · refine (RecordDatum.heq_ocast _ _ _).trans (HEq.trans ?_ e4.symm)
    rw [e5]
    refine HEq.trans ?_ (RecordDatum.heq_ocast _ _ _).symm
    exact RecordDatum.heq_otensor (by rw [← cellWord_tensor]; rfl) rfl rfl rfl e8.symm HEq.rfl
  · refine (RecordDatum.heq_ocast _ _ _).trans ?_
    rw [e6]
    refine HEq.trans ?_ (RecordDatum.heq_ocast _ _ _).symm
    refine RecordDatum.heq_otensor rfl rfl rfl (by rw [← cellWord_tensor]; rfl) HEq.rfl ?_
    rw [e7]
    exact RecordDatum.heq_oadj (by rw [← cellWord_tensor]; rfl) rfl e8.symm

set_option maxHeartbeats 1600000 in
include snake in
/-- **The realized vacuum projection of a block is its own mate for the nested cap of the block word**
(Section 15): `CellVacSelfMate`, from the realized form of the vacuum as the nested cap cut by the
projection (`CellVacFormCap`) and the naturality of the realized projection. -/
theorem cellVacSelfMate_of (hNe : CellNatural Y N R' X E (𝟙 (blockWord Y b)))
    (hcX : CellVacFormCap Y N R' X E hK hO snake b) : CellVacSelfMate Y N R' X E hK hO snake b := by
  have h1 : InducedCategory.Hom.hom (𝟙 (blockWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have he : (Rn).OBimod (RLaws) (cellVacIdRec Y N R' X E hK hO b) := obimod_realNat Y N R' X E hK hO h1 hNe
  have hee : RecordDatum.ocomp (RLaws) (cellVacIdRec Y N R' X E hK hO b) (cellVacIdRec Y N R' X E hK hO b) =
      cellVacIdRec Y N R' X E hK hO b :=
    (ocomp_realNat Y N R' X E hK hO h1 h1).trans (realNat_of_eq Y N R' X E hK hO (Category.id_comp _) _ h1)
  have hea : RecordDatum.oadj (RLaws) (cellVacIdRec Y N R' X E hK hO b) = cellVacIdRec Y N R' X E hK hO b :=
    (oadj_realNat Y N R' X E hK hO h1 ((EActY).adjoint_mem h1)).trans
      (realNat_of_eq Y N R' X E hK hO ((AWY).adjoint_id (blockWord Y b)) _ h1)
  have hpiv : (Rn).PivotalBends' := X.adjoinWireDatum_pivotalBends' E false
  have hdag := RecordDatum.OPairing.block_evaluation_eq_adjoint (RLaws) snake hpiv (cw true) rfl
  have hsn := RecordDatum.OPairing.sandwich_of_snake (PBn) hdag he hee hea
    (cellVac_compressedSnake Y N R' X E hK hO snake b hcX)
  unfold CellVacSelfMate
  exact RecordDatum.OPairing.block_cap_selfMate (RLaws) snake
    (RecordDatum.adjoinWire_standardBends (X.fused_standardBendsSys E.srt E.rs E.readerL)
      (X.fusedWire_lawsSys E.srt E.rs E.readerL false)) hpiv (cw true) rfl
    he hee hea hsn

end RNatCell

end SymPlGH.Evaluation.Odd.Record
