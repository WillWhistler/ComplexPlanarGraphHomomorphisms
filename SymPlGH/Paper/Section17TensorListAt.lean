module

public import SymPlGH.Paper.Section17TensorListGraded
public import SymPlGH.Paper.Section17TensorListTables
public import SymPlGH.Paper.Section17LoopWeightsInputsEvery

/-! # Lemma 17.29 at the inputs of the normal form, in a single field -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary SymPlGH.Geometry SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
attribute [local instance] CutQCoords.grp CutQCoords.deq CutQCoords.nz CutQTables.nzR CutQTables.nzT

variable (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
  (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)

set_option maxHeartbeats 6000000 in
/-- Type M, at the gauge of the list. The graded statement uses the actual degree
of every slot, including the multiplicity strand of an odd letter. -/
def MatrixListAtField : Prop :=
    ∃ (hμ : I.μ = 1)
      (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
      (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
      (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
      (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
      (Kx : ℕ) (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
      (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
      (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
      (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
        (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
        liveX πX)
      (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2)
      (_hGP : CutGaugeMPar (physRoles T R) (physLetterT T R)
        (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
        famA rowA colA blkX rowX colX multX τA multPar),
      PlainCfgAtCut T I hμ R V famA rowA colA blkX rowX colX multX m₀ liveX πX hGM ∧
      ∃ parI : Fin (cutSlotN T I R Kx) → ZMod 2, parI 0 = 0 ∧
        (∀ a, parI (cutSlotE T I R Kx a) = cutSlotPar I R multPar a) ∧
        GradedCfgAtCut T I hμ R V famA rowA colA blkX rowX colX multX m₀ liveX πX hGM parI

set_option maxHeartbeats 6000000 in
/-- Type Q. Both orientations are read from the same gauge, split and fixed alphabet. -/
def CliffordListAtField : Prop :=
    ∃ (hμ : I.μ = 2) (G : CutQGauge I hμ R)
      (d : CutQSplitDataG I hμ R G) (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I)
      (Rd : CutQCupSecsAt d) (Ec : CutQCupSectorsAt d) (Ad : CutQTAlphabetData d Rd.rdS),
      G.V = V ∧ QCodeLocalFormAt d hRI Rd Ec Ad ∧ QCodeReflLocalFormAt d hRI Rd Ec Ad

/-- The exact arrays used at the cut. The field, the reader coordinates and the
choice of gauge are shared by the table laws and the local forms. -/
def TensorListAtCut : Prop :=
  ∃ (extra : Finset ℂ) (R : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hU : ∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1),
    CutTensorField T I R V ∧ CutArrayLaws T I R ∧
      (∀ t₀, ListTablesAtCut T I R (FibreGauge.ofLetters I.Rg V hU) t₀) ∧
      (MatrixListAtField T I R V ∨ CliffordListAtField T I R V)

set_option maxHeartbeats 40000000 in
theorem tensorList_matrix_at_cut (hμ : I.μ = 1) : TensorListAtCut T I := by
  obtain ⟨R₁⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  have hσ₁ : Function.Injective (physLetterT T R₁) := (compiledLetterIdx Lf.period).symm.injective
  obtain ⟨V, famA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, τA, multPar, hGM₁, hGP₁⟩ :=
    exists_cutGaugeMPar_inputs T I hμ R₁ hσ₁ I.hTfPar (fun x l m => I.toCutRecordCore.hcupPar R₁ x l m)
  obtain ⟨extra, R, hT⟩ := cutTensorField_exists T I R₁ V hGM₁.alg
  have hGM := cutGaugeM_of_field T I R R₁ V famA rowA colA blkX rowX colX multX liveX πX hGM₁
  have hGP := cutGaugeMPar_of_field T I R R₁ V famA rowA colA blkX rowX colX multX τA multPar hGP₁
  obtain ⟨parI, hp0, hpS⟩ := exists_slotPar (cutSlotE T I R _) (cutSlotPar I R multPar)
    (cutSlotE_ne_zero T I R _)
  refine ⟨extra, R, V, hGM.unitary, hT, hT.laws, listTablesAtCut T I R V hGM.unitary hT,
    Or.inl ⟨hμ, famA, rowA, colA, blkX, rowX, colX, _, multX, 0, liveX, πX, hGM, τA, multPar, hGP, ?_,
      parI, hp0, hpS, ?_⟩⟩
  · exact plainCfgAtCut T I hμ R V famA rowA colA blkX rowX colX multX 0 liveX πX hGM
  · exact gradedCfgAtCut T I hμ R V famA rowA colA blkX rowX colX multX 0 liveX πX hGM τA multPar hGP parI hp0 hpS

set_option maxHeartbeats 40000000 in
theorem tensorList_clifford_at_cut (hμ : I.μ = 2) : TensorListAtCut T I := by
  obtain ⟨R₁⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  obtain ⟨V, famA, multA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, hGQ₁⟩ :=
    cut_gauge_q_exists_at T I hμ R₁
  obtain ⟨extra, R, hT⟩ := cutTensorField_exists T I R₁ V hGQ₁.alg
  let G : CutQGauge I hμ R := ⟨V, famA, multA, rowA, colA, blkX, rowX, colX, multX, liveX, πX,
    cutGaugeQ_of_field I hμ R R₁ hGQ₁⟩
  have hE := hT.entries
  obtain ⟨s, φ, hst⟩ := cut_q_twists_exist T I hμ
  obtain ⟨d⟩ := cutQSplitDataExist_of cut_q_twist_port_laws T I hμ R G hE s φ hst (cutQBitLaws_of_twists I hμ hst R)
  have hRI := hE.hRf _ hE.hIK
  obtain ⟨Rd⟩ := cut_q_cup_secs_exist T I hμ R G d
  obtain ⟨Ec⟩ := cut_q_cup_sectors_exist T I hμ R G d
  obtain ⟨Ad⟩ := cutQTAlphabetDataExist_of (cutQTSlotFramesExist_of_tables cut_qt_slot_tables_exist) T I hμ R hRI G d Rd Ec
  exact ⟨extra, R, V, G.gauge.unitary, hT, hT.laws, listTablesAtCut T I R V G.gauge.unitary hT,
    Or.inr ⟨hμ, G, d, hRI, Rd, Ec, Ad, rfl, qCode_localFormAt d hRI Rd Ec Ad, qCodeRefl_localFormAt d hRI Rd Ec Ad⟩⟩

theorem tensorList_at_cut : TensorListAtCut T I :=
  I.hμ12.elim (tensorList_matrix_at_cut T I) (tensorList_clifford_at_cut T I)

/-- The one-field list at the problem inputs, with weights at every outer label.
This uses the cut producers for both ordinary and fermionic fibres. -/
theorem lemma_17_29_list_at_inputs {q : ℕ} (P : Presentation q)
    (Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y))
    (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
    (frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table))
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lf.period) (hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0) [NeZero Lf.period]
    (hord : 2 ≤ Lf.order) :
    ∃ T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀, ∃ I : CutRecordInputs T,
      cutRecordCoreWeightsAll I.toCutRecordCore ∧ TensorListAtCut T I := by
  obtain ⟨T, I, h⟩ := cutInputsEveryAll_weightsAll P Lf hdiag scale frt hr₀ hrh₀ hW₀ hord
  exact ⟨T, I, h, tensorList_at_cut T I⟩

end SymPlGH.Paper.Section17
