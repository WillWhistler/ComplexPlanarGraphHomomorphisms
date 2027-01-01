module

public import SymPlGH.Paper.Section17EntriesCut
public import SymPlGH.Evaluation.Ordinary.Record.RecordsFromCutGauge
public import SymPlGH.Paper.Section17NumberFieldPrintedConfigured

/-!
# Lemma 17.29 (b) at the cut: the configured arrays of the plain atoms

With multiplicity one on the corners of `A` and even matrix units, the cut builds the frames of the strands of the
plain atoms from a coherent matrix-unit gauge (`exists_entriesInternals_cutRecord`): the frames of the key blocks
`keyFrL`, `keyFrRL`, `keyPlainML` at the coordinates of the gauge, at the parities zero. At these frames the
configured arrays of the coupons (`cfgMat`) have slot form at every configuration and face label, their moves are
homogeneous and their entries algebraic (`PlainCfgAtCut`, `plainCfgAtCut`); and the gauge data exist at every
presentation of the normal form with record tags and inputs at the cut with multiplicity one
(`plainCfg_exists_at_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false


namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity ZChart recordZPalette recordZCodeOps recordZLetterBends)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum star_mem_algNum)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker


section Assembly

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
local notation "BPal" => (cutPalB I.toCutPalData)

set_option hygiene false in
local notation "BOps" => (cutOpsB I.toCutPalData)

set_option hygiene false in
local notation "QB" => (RQ_rRealB I.toCutPalData)

set_option hygiene false in
local notation "GB" => (gRZ_rRealB I.toCutPalData T R)

set_option hygiene false in
local notation "QBl" => (RQl_rRealB I.toCutPalData)

set_option hygiene false in
local notation "PL" => (someL (physLetterT T R))

set_option hygiene false in
local notation "PSig" => (withReaders (physTables T R).signature)

set_option hygiene false in
local notation "KR" => (RingHom.fieldRange R.L.complexEmbedding)

set_option hygiene false in
local notation "GG" => (FibreGauge.ofLetters I.Rg V hGM.unitary)

set_option hygiene false in
local notation "PΦ" => (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary)))

set_option hygiene false in
local notation "PC" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C)

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
    codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c
      (I.e v))

set_option hygiene false in
local notation "PtX" =>
  (physPtX T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C I.toCutPalData.RQl
    QBl I.e)

set_option hygiene false in
local notation "PPt" =>
  (gaugePt (physRoles T R) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R) fam I.tagIx
    (physPtX T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C I.toCutPalData.RQl
      QBl I.e))

set_option hygiene false in
local notation "PG" =>
  (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
    (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map
      ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c)

set_option hygiene false in
local notation "MFr" =>
  (cutFrM (physRoles T R) I.tagTr I.lineR cutTrXL I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R)
    I.Tf I.grOf (· = cutL .even) fam mult I.tagIx enc rowI colI blkXM multXM encA encE encX ιAM H hinjA hinjX)

set_option hygiene false in
local notation "MTup" =>
  (cutTupM (physRoles T R) I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) (physLetterT T R) fam mult enc rowI colI
    blkXM multXM encA encE encX ιAM)

set_option hygiene false in
local notation "RMat" =>
  (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
    (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) (gRZ T R I.Z)
      fun c h => (GB c h).mem)
    (rootScale I.J₀ (physRoles T R)))


set_option maxHeartbeats 8000000 in
/-- **The configured arrays at the cut, plain atoms** (Lemma 17.29 (b) with multiplicity one on the corners of `A`):
at the gauge data of the cut, with the frames that the cut builds from them (the frames of the key blocks `keyFrL`,
`keyFrRL`, `keyPlainML` at the coordinates of the gauge, as in `exists_entriesInternals_cutRecord`), at every
configuration and face label the complex configured arrays of the coupons have slot form (`RibbonFormS`), their moves
are homogeneous at the parities zero, and their entries are algebraic. -/
def PlainCfgAtCut [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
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
      liveX πX) : Prop :=
  have : Nonempty I.J₀ := ⟨I.x₀⟩
  have hσ : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective
  let dflt : ∀ y (l l' : I.J₀), I.Rg.Idx (.letter y) l l' → I.Gy y := fun y l l' i =>
    Classical.choice (nonempty_tag I.Tf I.grOf (· = cutL .even) I.TF y l l' i)
  let fam := cutFam (physRoles T R) (physLetterT T R) famA dflt
  have hMA : I.M (cutL .even) = I.B * I.B := by rw [I.hMA, hμ, Nat.mul_one]
  let mult := multMU (physRoles T R) (physLetterT T R) hMA I.hM rowA colA
  let rowI := mergeAX (physRoles T R) (physLetterT T R) rowA rowX 0
  let colI := mergeAX (physRoles T R) (physLetterT T R) colA colX 0
  let blkXM := mergeAX (physRoles T R) (physLetterT T R) (fun l m c => I.blkOf (famA l m c)) blkX
    (I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0))
  let multXM := mergeAX (physRoles T R) (physLetterT T R) (fun _ _ _ => m₀) multX m₀
  let liveI := mergeAX (physRoles T R) (physLetterT T R) (fun _ _ _ => true) liveX true
  let ιAM := cutIota (physRoles T R) (physLetterT T R) (I.ιA (cutL .even))
  have H : GaugeTags (physRoles T R) I.tagTr I.lineR cutTrXL I.Pp GG (physLetterT T R) I.Tf I.grOf
      (· = cutL .even) fam mult I.tagIx :=
    gaugeTagsM (ρ := physRoles T R) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (P := I.Pp)
      (σ' := physLetterT T R) (LB := cutLB T R) (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even))
      (tagIx := I.tagIx) (ML := I.mL) (MR := I.mR) (ιg := I.ιA (cutL .even)) (blkOf := I.blkOf) (V := V)
      (famA := famA) (rowA := rowA) (colA := colA) (blkX := blkX) (rowX := rowX) (colX := colX) (multX := multX)
      (liveX := liveX) (πX := πX) (dflt := dflt) (TF := I.TF) (hMA := hMA) (hone := I.hone) (hsub := I.hsub)
      (hM := I.hM) (hGM := hGM)
      (hsortTagged := fun x hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · rfl
        · exact absurd rfl (hX o))
      (htagGrade := fun x v hx hX => by
        rcases physSort_cases T R x hx with rfl | ⟨o, rfl⟩
        · exact I.htagGrade v
        · exact absurd rfl (hX o))
      (hxShift := fun b l l' i => cutTrXL_smul b (I.hxShift b l l' i)) (hlines := I.hlines)
  have hinjA := cutM_hinjA (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  have hinjX := cutM_hinjX (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀) (hσ := hσ) (hGM := hGM)
  let N₁ := Fintype.card (Σ x : Fin (physTables T R).letters, I.J₀ × I.J₀ × I.Gy (PL x) × Fin (I.M (PL x)))
  let N₂ := Fintype.card (Σ x : Fin (physTables T R).letters, I.J₀ × I.Gy (PL x) × Fin I.B)
  let N₃ := Fintype.card (CutXSlot I.J₀ I.Blk I.B)
  let N₄ := Fintype.card (I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx)
  let n := N₁ + N₂ + N₃ + N₄ + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have h₁ : N₁ ≤ n := (((Nat.le_add_right N₁ N₂).trans (Nat.le_add_right _ N₃)).trans (Nat.le_add_right _ N₄)).trans
    (Nat.le_add_right _ 1)
  have h₂ : N₂ ≤ n := (((Nat.le_add_left N₂ N₁).trans (Nat.le_add_right _ N₃)).trans (Nat.le_add_right _ N₄)).trans
    (Nat.le_add_right _ 1)
  have h₃ : N₃ ≤ n := ((Nat.le_add_left N₃ (N₁ + N₂)).trans (Nat.le_add_right _ N₄)).trans (Nat.le_add_right _ 1)
  have h₄ : N₄ ≤ n := (Nat.le_add_left N₄ (N₁ + N₂ + N₃)).trans (Nat.le_add_right _ 1)
  let enc : ∀ x : Fin (physTables T R).letters, I.J₀ × I.J₀ × I.Gy (PL x) × Fin (I.M (PL x)) ↪ Fin n := fun x =>
    embFin _ ((Fintype.card_le_of_embedding (Function.Embedding.sigmaMk (β := fun x : Fin (physTables T R).letters =>
      I.J₀ × I.J₀ × I.Gy (PL x) × Fin (I.M (PL x))) x)).trans h₁)
  let encA : ∀ x : Fin (physTables T R).letters, I.J₀ × I.Gy (PL x) × Fin I.B ↪ Fin n := fun x =>
    embFin _ ((Fintype.card_le_of_embedding (Function.Embedding.sigmaMk (β := fun x : Fin (physTables T R).letters =>
      I.J₀ × I.Gy (PL x) × Fin I.B) x)).trans h₂)
  let encE : CutXSlot I.J₀ I.Blk I.B ↪ Fin n := embFin _ h₃
  let encX : I.J₀ × I.J₀ × (I.Blk × I.Blk) × Fin Kx ↪ Fin n := embFin _ h₄
  have : Nonempty (I.Gl × Fin n) := ⟨(1, 0)⟩
  have : NeZero (Fintype.card (I.Gl × Fin n)) := ⟨Fintype.card_ne_zero⟩
  let crd : I.Gl × Fin n ↪ Fin (Fintype.card (I.Gl × Fin n)) := (Fintype.equivFin _).toEmbedding
  ∀ (τ : Config I.D) (l : I.J₀),
    RibbonFormS (fun _ => 0) (sOf (physRoles T R)) (cfgMat (physRoles T R) (physRoleOf T R) I.tagTr I.lineR cutTrXL crd
        (keyFrL R.L.complexEmbedding crd (fun _ => 0) (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup)
        (keyFrRL I.tagTr (trXv I.tagTr cutTrXL) R.L.complexEmbedding crd (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup)
        (fun _ _ _ => 0) (keyPlainML R.L.complexEmbedding crd (fun _ => 0) (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup) R.σ (fun _ => 0) τ l)
      (fun c => (cfgProg (physRoles T R) (physRoleOf T R) I.tagTr I.lineR cutTrXL crd
        (keyFrL R.L.complexEmbedding crd (fun _ => 0) (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup)
        (keyFrRL I.tagTr (trXv I.tagTr cutTrXL) R.L.complexEmbedding crd (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup)
        (fun _ _ _ => 0) (keyPlainML R.L.complexEmbedding crd (fun _ => 0) (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup) R.σ (fun _ => 0) τ l c).map Prod.fst) ∧
    (∀ c, ∀ μ ∈ cfgProg (physRoles T R) (physRoleOf T R) I.tagTr I.lineR cutTrXL crd
        (keyFrL R.L.complexEmbedding crd (fun _ => 0) (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup)
        (keyFrRL I.tagTr (trXv I.tagTr cutTrXL) R.L.complexEmbedding crd (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup)
        (fun _ _ _ => 0) (keyPlainML R.L.complexEmbedding crd (fun _ => 0) (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup) R.σ (fun _ => 0) τ l c, MoveHomog (fun _ => 0) μ) ∧
    (∀ c y x, IsAlgebraic ℚ (cfgMat (physRoles T R) (physRoleOf T R) I.tagTr I.lineR cutTrXL crd
        (keyFrL R.L.complexEmbedding crd (fun _ => 0) (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup)
        (keyFrRL I.tagTr (trXv I.tagTr cutTrXL) R.L.complexEmbedding crd (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup)
        (fun _ _ _ => 0) (keyPlainML R.L.complexEmbedding crd (fun _ => 0) (TagKeyBlocksP (physRoles T R) (physRoleOf T R) I.tagTr I.lineR PΦ (physLetterT T R) PPt PPt
        (fun z => physFam T R (cutPalB I.toCutPalData) (gRZ T R I.Z) GB PΦ RdF z) (fun _ => (0, 0)) cutEdgeKeys
        cutExchKeys (fun _ j => j = 1 ∨ j = 0 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 3 ∨ j = 2) (fun _ _ j => j = 1 ∨ j = 2)) MFr MTup) R.σ (fun _ => 0) τ l c y x))


set_option maxHeartbeats 8000000 in
/-- **The configured arrays at the cut, plain atoms, have slot form, homogeneous moves and algebraic entries.** -/
theorem plainCfgAtCut [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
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
      liveX πX) :
    PlainCfgAtCut T I hμ R V famA rowA colA blkX rowX colX multX m₀ liveX πX hGM := by
  dsimp only [PlainCfgAtCut]
  intro τ l
  exact ⟨cfg_ribbonFormS _ _ _ _ _ _ _ _ _ _ _ _ (physRoles_coupon_roleOf T R) τ l,
    fun c => cfg_homog _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => 0) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ => by simp)
      (fun _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ => by simp) τ l c,
    fun c y x => cfg_algebraic _ _ _ _ _ _ _ _ _ _ _ _ τ l c y x⟩

set_option maxHeartbeats 100000000 in
/-- **Lemma 17.29 (b) at the cut, plain atoms**: at every presentation of the normal form with record tags and inputs
at the cut with multiplicity one on the corners of `A`, there are a record field and a coherent matrix-unit gauge on it
(those of `exists_entriesInternals_cutAssemblyM`) at whose frames the configured arrays have slot form, homogeneous
moves and algebraic entries (`PlainCfgAtCut`). -/
theorem plainCfg_exists_at_cut [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) (hμ : I.μ = 1) :
    ∃ (extra : Finset ℂ) (R : PhysRecordField P (physCover T extra))
      (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
      (famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even))
      (rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B)
      (blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk)
      (rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B)
      (Kx : ℕ) (multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin Kx) (m₀ : Fin Kx)
      (liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool)
      (πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l)
      (hGM : CutGaugeM (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
        (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA rowA colA blkX rowX colX multX
        liveX πX),
      PlainCfgAtCut T I hμ R V famA rowA colA blkX rowX colX multX m₀ liveX πX hGM := by
  have hMA : I.M (cutL .even) = I.B * I.B := by rw [I.hMA, hμ, Nat.mul_one]
  obtain ⟨R₁⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  have hσ₁ : Function.Injective (physLetterT T R₁) := (compiledLetterIdx Lf.period).symm.injective
  have hA : MatrixUnitActs I.mL I.mR (cutL .even) := I.hmActA
  have : Nonempty I.Blk := ⟨(I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0)).1⟩
  have hKX : ∀ (b : Bool) (l m : I.J₀), Fintype.card (I.Rg.Idx (.letter (cutL (.odd b))) l m) ≤
      I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1 := fun b l m => by
    have h := I.hM (cutL (.odd b)) (letterX_ne_A (physRoles T R₁) (physLetterT T R₁) hσ₁ b) l m
    cases b
    · exact h.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · exact h.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hLd : ∀ (ℓ : LineLetter Lf.period) (a c : I.J₀),
      Fintype.card (I.Rg.Idx (.letter (cutL (CompiledLetter.ofLine ℓ))) a c) ≤ 1 := fun ℓ a c =>
    (I.hlines ℓ a c).trans_le (by split <;> omega)
  obtain ⟨V, famA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, hGM₁⟩ :=
    cut_gauge_m_exists (physRoles T R₁) I.Pp (physLetterT T R₁) (cutLB T R₁) I.mL I.mR (I.Tf (cutL .even))
      (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R₁ (.odd b) l m)
      (I.M (cutL (.odd false)) + I.M (cutL (.odd true)) + 1) hσ₁
      (fun g l m => I.TF.adjoint _ g l m) (fun g l m => I.TF.idem _ g l m)
      (fun g h l m hgh => I.TF.orth _ g h l m hgh) (fun l m => I.TF.sum _ l m)
      (fun g l m => (I.TF.rank _ g l m).trans_eq hMA) I.halg
      (fun g l m i p q => tagBlk_comm_units I.mL I.mR hA
        (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m)
        (I.Tf (cutL .even)) I.blkOf I.hTagBlk (fun g i p q l m => I.hGRm (I.grOf _ g) i p q l m) g i p q l m)
      (fun g l m => tagBlk_absorb I.mL I.mR hA
        (fun g l m => tagGradeSum I.Tf I.grOf (cutL .even) (I.grOf _ g) l m)
        (I.Tf (cutL .even)) I.blkOf I.hTagBlk g l m)
      I.hιA I.hιblk hA I.hmActX I.hmAlg
      (fun x l m => cupKB_unitary_of_cupStandard (physRoles T R₁) I.Pp (cutLB T R₁) x (I.hcupStd x) l m)
      (I.hC2 R₁) (I.hC3 R₁) (I.hCalg R₁) (I.hmBend R₁) hKX hLd
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T (cutNumsR T I R₁ V) I.htag
    (isAlgebraic_of_mem_cutNumsR T I R₁ V hGM₁.alg)
  let R := R₀.withRange
  exact ⟨_, R, V, famA, rowA, colA, blkX, rowX, colX, _, multX, 0, liveX, πX,
    cutGaugeM_of_field T I R R₁ V famA rowA colA blkX rowX colX multX liveX πX hGM₁,
    plainCfgAtCut T I hμ R V famA rowA colA blkX rowX colX multX 0 liveX πX
      (cutGaugeM_of_field T I R R₁ V famA rowA colA blkX rowX colX multX liveX πX hGM₁)⟩

end Assembly

end SymPlGH.Paper.Section17
