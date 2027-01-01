module

public import SymPlGH.Paper.Section17TensorListOccurrence
public import SymPlGH.Paper.Section17SlotFormCut

/-! # Lemma 17.29 (b) on the actual graded matrix frames at a cut -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

set_option hygiene false in
local notation "QB" => (RQ_rRealB I.toCutPalData)

set_option hygiene false in
local notation "GB" => (gRZ_rRealB I.toCutPalData T R)

set_option hygiene false in
local notation "QBl" => (RQl_rRealB I.toCutPalData)

set_option hygiene false in
local notation "GG" => (FibreGauge.ofLetters I.Rg V hGM.unitary)

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
    codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c
      (I.e v))

set_option hygiene false in
local notation "PPt" =>
  (gaugePt (physRoles T R) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R) fam I.tagIx
    (physPtX T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C I.toCutPalData.RQl
      QBl I.e))

set_option hygiene false in
local notation "PK" =>
  (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR
    (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) PPt PPt
    (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB
      (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) RdF z)
    (fun _ => (0, 0)) cutEdgeKeys cutExchKeys
    (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2))

set_option hygiene false in
local notation "MFr" =>
  (cutFrM (physRoles T R) I.tagTr I.lineR cutTrXL I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R)
    I.Tf I.grOf (· = cutL .even) fam mult I.tagIx enc rowI colI blkXM multXM encA encE encX ιAM H hinjA hinjX)

set_option hygiene false in
local notation "MTup" =>
  (cutTupM (physRoles T R) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R) fam mult enc rowI colI
    blkXM multXM encA encE encX ιAM)

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 10000000 in
/-- Configured arrays for the actual parity and frame of the keyed blocks.
Each array is in the common field, including the reader coupons. -/
def GradedCfgAtCut [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T)
    (hμ : I.μ = 1) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
    (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
    (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
    (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
      liveX πX)
    (parI : Fin (cutSlotN T I R Kx) → ZMod 2) : Prop :=
  let dflt := cutDfltK I
  let fam := cutFamK I R famA
  let mult := cutMultK I R hμ rowA colA
  let rowI := cutIdxK I R rowA rowX
  let colI := cutIdxK I R colA colX
  let blkXM := cutBlkK I R famA blkX
  let multXM := cutMultXK I R multX m₀
  let ιAM := cutIotaK I R
  let H : GaugeTags (physRoles T R) I.tagTr I.lineR cutTrXL I.Pp GG (physLetterT T R) I.Tf I.grOf
      (· = cutL .even) fam mult I.tagIx :=
    gaugeTagsM (ρ := physRoles T R) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (P := I.Pp)
      (σ' := physLetterT T R) (LB := cutLB T R) (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even))
      (tagIx := I.tagIx) (ML := I.mL) (MR := I.mR) (ιg := I.ιA (cutL .even)) (blkOf := I.blkOf) (V := V)
      (famA := famA) (rowA := rowA) (colA := colA) (blkX := blkX) (rowX := rowX) (colX := colX) (multX := multX)
      (liveX := liveX) (πX := πX) (dflt := dflt) (TF := I.TF) (hMA := cut_ma I hμ) (hone := I.hone)
      (hsub := I.hsub) (hM := I.hM) (hGM := hGM)
      (hsortTagged := fun x hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · rfl
        · exact absurd rfl (hX o))
      (htagGrade := fun x v hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · exact I.htagGrade v
        · exact absurd rfl (hX o))
      (hxShift := fun b l l' i => cutTrXL_smul b (I.hxShift b l l' i)) (hlines := I.hlines)
  let hinjA := cutM_hinjA (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  let hinjX := cutM_hinjX (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀)
    (hσ := (compiledLetterIdx Lf.period).symm.injective) (hGM := hGM)
  let enc := cutEnc T I R Kx
  let encA := cutEncA T I R Kx
  let encE := cutEncE T I R Kx
  let encX := cutEncX T I R Kx
  have : Nonempty (I.Gl × Fin (cutSlotN T I R Kx)) := ⟨(1, 0)⟩
  have : NeZero (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) := ⟨Fintype.card_ne_zero⟩
  let crd : I.Gl × Fin (cutSlotN T I R Kx) ↪ Fin (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) :=
    (Fintype.equivFin _).toEmbedding
  let parS : Fin (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) → ZMod 2 := fun s =>
    parI ((Fintype.equivFin (I.Gl × Fin (cutSlotN T I R Kx))).symm s).2
  let L := keyFrL R.L.complexEmbedding crd parS PK MFr MTup
  let C := keyFrRL I.tagTr (trXv I.tagTr cutTrXL) R.L.complexEmbedding crd PK MFr MTup
  let S := keyFrSh R.L.complexEmbedding crd parS parI PK MFr MTup
  let B := keyPlainML R.L.complexEmbedding crd parS PK MFr MTup
  (∀ (kt : ℕ) (t : Fin kt → Fin I.D), ListFaceReadings R.L R.σ
    (compiledMLP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR cutTrXL crd L C S B R.σ parS t)
    (cfgOccurrence (physRoles T R) (physRoleOf T R) I.tagTr I.lineR cutTrXL crd L C S B R.σ parS t)) ∧
    ∀ (τ : Config I.D) (l : I.J₀),
      let A := cfgMat (physRoles T R) (physRoleOf T R) I.tagTr I.lineR cutTrXL crd L C S B R.σ parS τ l
      let D := cfgProg (physRoles T R) (physRoleOf T R) I.tagTr I.lineR cutTrXL crd L C S B R.σ parS τ l
      RibbonFormS parS (sOf (physRoles T R)) A (fun c => (D c).map Prod.fst) ∧
        (∀ c, ∀ μ ∈ D c, MoveHomog parS μ) ∧
        (∀ c, EntriesIn (RingHom.fieldRange R.L.complexEmbedding) (A c)) ∧
        (∀ c y x, IsAlgebraic ℚ (A c y x))

set_option maxHeartbeats 10000000 in
/-- The slot parities are those supplied by the coherent matrix-unit gauge. -/
theorem gradedCfgAtCut [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) (hμ : I.μ = 1) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
    (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
    (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
    (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
    {Kx : ℕ} (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
    (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
    (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
    (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
      liveX πX)
    (τA : I.J₀ → I.J₀ → I.Gy (cutL .even) → ZMod 2) (multPar : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx → ZMod 2)
    (hGP : CutGaugeMPar (physRoles T R) (physLetterT T R)
      (I.ιA (cutL .even)) I.blkOf (fun y => I.par (.letter y)) I.upar V
      famA rowA colA blkX rowX colX multX τA multPar)
    (parI : Fin (cutSlotN T I R Kx) → ZMod 2) (hp0 : parI 0 = 0)
    (hpS : ∀ a, parI (cutSlotE T I R Kx a) = cutSlotPar I R multPar a) :
    GradedCfgAtCut T I hμ R V famA rowA colA blkX rowX colX multX m₀ liveX πX hGM parI := by
  have hKS := cutKeySumsExists T I hμ R V famA rowA colA blkX rowX colX multX m₀ liveX πX hGM τA multPar
    hGP parI hp0 hpS
  have : Nonempty (I.Gl × Fin (cutSlotN T I R Kx)) := ⟨(1, 0)⟩
  have : NeZero (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) := ⟨Fintype.card_ne_zero⟩
  let crd : I.Gl × Fin (cutSlotN T I R Kx) ↪ Fin (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) :=
    (Fintype.equivFin _).toEmbedding
  let parS : Fin (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) → ZMod 2 := fun s =>
    parI ((Fintype.equivFin (I.Gl × Fin (cutSlotN T I R Kx))).symm s).2
  have hpar : ∀ g j, parS (crd (g, j)) = parI j := fun g j =>
    congrArg (fun p => parI p.2) ((Fintype.equivFin (I.Gl × Fin (cutSlotN T I R Kx))).symm_apply_apply (g, j))
  dsimp only [CutKeySums] at hKS
  dsimp only [GradedCfgAtCut]
  refine ⟨fun _ t => cfgOccurrence_reads _ _ _ _ _ _ _ _ _ _ _ _ R.hσ t, ?_⟩
  intro τ l
  refine ⟨cfg_ribbonFormS _ _ _ _ _ _ _ _ _ _ _ _ (physRoles_coupon_roleOf T R) τ l, ?_, ?_,
    fun c y x => cfg_algebraic _ _ _ _ _ _ _ _ _ _ _ _ τ l c y x⟩
  · exact cfg_homog _ _ _ _ _ _ _ _ _ _ _ _ parI hpar
      (homogMat_keyFrL R.L.complexEmbedding crd parS parI _ _ _ hKS)
      (homogMat_keyFrRL I.tagTr (trXv I.tagTr cutTrXL) R.L.complexEmbedding crd parS parI _ _ _ hKS)
      (fun sl τ l h => homogMat_keyPlainML R.L.complexEmbedding crd parS parI _ _ _ hpar hKS sl τ l h) τ l
  · intro c y x
    exact ⟨_, rfl⟩

end SymPlGH.Paper.Section17
