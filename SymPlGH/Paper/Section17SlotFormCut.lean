module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyOdd
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutKeySumsProof
public import SymPlGH.Paper.Section17EntriesCutM
public import SymPlGH.Paper.Section17EntriesForm
public import SymPlGH.Paper.Section17SlotFormRoles

/-!
# Lemma 17.27 at the cut: blocks of type M with matrix units of any parity

For every presentation of the normal form with record tags and inputs at the cut whose corners of `A` carry the
multiplicity one, the matrix units of any parities, the physical record tables have face entries with the data of the
proof of Lemma 17.27 (`exists_entriesInternals_cutRecordOdd`) and its printed conclusions
(`entries_matrix_parity`): every array has slot form on the printed slots, each strand being the sum of its even and
its odd slot, and the closed diagram is a sum of programs on slots, one for each choice of the parities of the arcs of
its cups, carried out on arcs. The moves of the atoms are homogeneous because the frames of the gauge are
(`atomMovesP_homog`, from `homogMat_keyFrL`, `homogMat_keyFrRL`, `homogMat_keyPlainML`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Paper.Section17Slots (atomMovesP_homog)
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum)
open SymPlGH.OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open scoped Matrix Kronecker

section OddAssembly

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
local notation "PL" => (someL (physLetterT T R))

set_option hygiene false in
local notation "BPal" => (cutPalB I.toCutPalData)

set_option hygiene false in
local notation "KR" => (RingHom.fieldRange R.L.complexEmbedding)

set_option hygiene false in
local notation "BOps" => (cutOpsB I.toCutPalData)

set_option hygiene false in
local notation "PSig" => (withReaders (physTables T R).signature)

set_option hygiene false in
local notation "PG" =>
  (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
    (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map
      ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c)

set_option hygiene false in
local notation "QB" => (RQ_rRealB I.toCutPalData)

set_option hygiene false in
local notation "GB" => (gRZ_rRealB I.toCutPalData T R)

set_option hygiene false in
local notation "RMat" =>
  (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
    (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) (gRZ T R I.Z)
      fun c h => (GB c h).mem)
    (rootScale I.J₀ (physRoles T R)))

set_option hygiene false in
local notation "QBl" => (RQl_rRealB I.toCutPalData)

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

/-- **The face entries with the data of the proof of Lemma 17.27 from the inputs at the cut and a graded
coherent matrix-unit gauge on the record field**: on blocks of type M with multiplicity one on the corners of `A`
(`hμ`), with the matrix units of any parities, when the embedding of the record field reaches the numbers of
`nonempty_faceEntries_cutRecord` and the keyed blocks have constant parity sums at the index slots (`hF`), so that
the frames are homogeneous of their shifts (`keyFrSh`). The parities of the coordinates are those of the gauge
(`CutGaugeMPar`, `cutCorePar`), the projectors of the tags of the typed `X` are even, their components being
components of even maps along even opened points (`codeCompOf_even`), the coupon maps carry the units with the signs
of the parities (`cutCouponUnitLaws`), and the implementers are homogeneous (`CutRecordCore.himplDeg`); the moves of
the atoms are then homogeneous (`atomMovesP_homog`). -/
theorem exists_entriesInternals_cutRecordOdd [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) (hμ : I.μ = 1) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hRf : ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, R.L.complexEmbedding (R.f z) = z)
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
    (hVK : ∀ y l m, EntriesIn KR (V y l m))
    (hJK : ∀ (a : Fin (withReaders (physTables T R).signature).coupons) (x : Fin (physTables T R).letters)
      (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (withReaders (physTables T R).signature).input a ∨
        (x :: w) <:+ (withReaders (physTables T R).signature).output a) → ∀ l m : I.J₀,
      EntriesIn KR (I.Rg.J (.letter (PL x)) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.J (ofList PL [x]) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.map (appInv (F := BPal) PL [x] w) l m))
    (hUK : ∀ (x : Fin (physTables T R).letters) (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ l m) ∧
        EntriesIn KR (I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ l m))
    (hGK : ∀ c h (l m : I.J₀), EntriesIn KR
      (I.Rg.map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ l m))
    (hQK : ∀ x (b c : I.J₀) (v : Fin I.D), EntriesIn KR
      (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)))
    (hSK : ∀ x, I.rqScale x ∈ RingHom.fieldRange R.L.complexEmbedding)
    (hPK : ∀ x (l m : I.J₀), EntriesIn KR
      (I.Rg.map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ l m))
    (hF : ∀ parI : Fin (cutSlotN T I R Kx) → ZMod 2, parI 0 = 0 →
      (∀ a, parI (cutSlotE T I R Kx a) = cutSlotPar I R multPar a) →
      CutKeySums T I hμ R V famA rowA colA blkX rowX colX multX m₀ liveX πX hGM parI) :
    ∃ E : FaceEntries P, Nonempty (EntriesInternals E) := by
  have : Nonempty I.J₀ := ⟨I.x₀⟩
  have hσ : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective
  have hK : ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, star z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => PhysRecordField.star_mem_range R hz
  have hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := BPal) (0 : Mat (BPal).dim X Y) :=
    rReal_zero_cutPalB I.toCutPalData
  -- the data of the coordinates from the gauge
  let dflt := cutDfltK I
  let fam := cutFamK I R famA
  let mult := cutMultK I R hμ rowA colA
  let rowI := cutIdxK I R rowA rowX
  let colI := cutIdxK I R colA colX
  let blkXM := cutBlkK I R famA blkX
  let multXM := cutMultXK I R multX m₀
  let liveI := cutLiveK I R liveX
  let ιAM := cutIotaK I R
  have H : GaugeTags (physRoles T R) I.tagTr I.lineR cutTrXL I.Pp GG (physLetterT T R) I.Tf I.grOf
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
  -- the index slots at the cut
  have hexM := cutM_hexM (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  have hinjA := cutM_hinjA (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  have hinjX := cutM_hinjX (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀) (hσ := hσ) (hGM := hGM)
  have hL := cutM_hL (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  have hR := cutM_hR (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  -- the encodings of the strands, disjoint and avoiding the index zero, and the parities of the index slots
  let enc := cutEnc T I R Kx
  let encA := cutEncA T I R Kx
  let encE := cutEncE T I R Kx
  let encX := cutEncX T I R Kx
  have : Nonempty (I.Gl × Fin (cutSlotN T I R Kx)) := ⟨(1, 0)⟩
  have : NeZero (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) := ⟨Fintype.card_ne_zero⟩
  let crd : I.Gl × Fin (cutSlotN T I R Kx) ↪ Fin (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) :=
    (Fintype.equivFin _).toEmbedding
  obtain ⟨parI, hp0, hpS⟩ := exists_slotPar (cutSlotE T I R Kx) (cutSlotPar I R multPar)
    (cutSlotE_ne_zero T I R Kx)
  let parS : Fin (Fintype.card (I.Gl × Fin (cutSlotN T I R Kx))) → ZMod 2 := fun s =>
    parI ((Fintype.equivFin (I.Gl × Fin (cutSlotN T I R Kx))).symm s).2
  have hpar : ∀ g j, parS (crd (g, j)) = parI j := fun g j =>
    congrArg (fun p => parI p.2) ((Fintype.equivFin (I.Gl × Fin (cutSlotN T I R Kx))).symm_apply_apply (g, j))
  have hKS : KeySumFacts crd parI PK MFr MTup := hF parI hp0 hpS
  -- the parities of the coordinates
  let Γc := cutGammaK I R V hGM.unitary famA rowA colA rowX colX blkX multX m₀ τA multPar
  have hptX := cutPtX_par I R m₀ hGM τA multPar hGP
  have hpU := cutSlot_unit I R m₀ hGM hμ parI hp0
  have hΓX := cutParT_X I R m₀ hGM τA multPar hμ parI hpS
  have hblkA := cutBlkK_coreA I R GG famA blkX multX m₀
  -- the controlled projectors
  have hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R BPal PΦ PC I.toCutPalData.RQl QBl I.e z = ptAt PΦ PL PPt (List.ofFn z) := fun z =>
    physPj_gauge T R BPal I.Pp GG I.C I.toCutPalData.RQl QBl I.e I.tagTr I.lineR cutTrXL I.Tf I.grOf (· = cutL .even)
      fam mult I.tagIx H (cutRecord_hRQAl T I R) z
  -- the entries of the gauged fibre lie in the range of the embedding
  have hQ : ∀ x b c i, EntriesIn KR (codeCompOf PC ⟨I.RQ x, (QB x).mem⟩ b c i) := fun x b c i =>
    codeCompOf_gauge_entriesIn I.C hK V hGM.unitary hVK _ b c i
      ((congrArg (fun j => EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c j))
        (I.e.apply_symm_apply i)).mp (hQK x b c (I.e.symm i)))
  have hQl : ∀ x b c i, EntriesIn KR (codeCompOf PC ⟨I.toCutPalData.RQl x, (QBl x).mem⟩ b c i) := fun x b c i =>
    codeCompOf_smul_entriesIn PC (inv_mem (hSK x)) ⟨I.RQ x, (QB x).mem⟩ b c i (hQ x b c i)
  have hPGe : ∀ x b c, EntriesIn KR (PG x b c) := fun x b c =>
    gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hPK x b c)
  have hUe : ∀ (x : Fin (physTables T R).letters) (b c : I.J₀),
      EntriesIn KR ((PΦ).map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn KR ((PΦ).map ⟨_, mem_unitR' (.letter (PL x))⟩ b c) := fun x b c =>
    ⟨gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hUK x b c).1,
      gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hUK x b c).2⟩
  have hGe : ∀ c h b d, EntriesIn KR ((PΦ).map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ b d) := fun c h b d =>
    gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b d (hGK c h b d)
  have hJe : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (ofList PL [x]) (ofList PL w) b c) := fun a x w h b c =>
    gauge_J_entriesIn I.Rg V hGM.unitary hK hVK _ _ b c (hJK a.1 x w h b c).2.1
  have hAe : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).map (appInv (F := BPal) PL [x] w) b c) := fun a x w h b c =>
    gauge_map_entriesIn I.Rg V hGM.unitary hK hVK _ b c (hJK a.1 x w h b c).2.2
  have hJLe : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (.letter (PL x)) (ofList PL w) b c) := fun a x w h b c =>
    gauge_J_entriesIn I.Rg V hGM.unitary hK hVK _ _ b c (hJK a.1 x w h b c).1
  have hJLc : ∀ (k : Fin (physTables T R).signature.coupons) (x : Fin (physTables T R).letters)
      (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (physTables T R).signature.input k ∨ (x :: w) <:+ (physTables T R).signature.output k) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (.letter (PL x)) (ofList PL w) b c) := fun k x w h b c =>
    gauge_J_entriesIn I.Rg V hGM.unitary hK hVK _ _ b c (hJK (Fin.castAdd _ k) x w
      (h.imp (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_input_coupon _ k)).mpr h')
        (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_output_coupon _ k)).mpr h')) b c).1
  -- the tag of the tables carrying the rest of the read projections
  let t₀ : Fin I.D := ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩
  refine exists_entriesInternals_cutM (T := T) (R := R) (F := BPal) (Pp := I.Pp) (gg := GG) (C₀ := I.C) (O := BOps)
    (RQℓ := I.toCutPalData.RQl) (hRQℓ := QBl) (RQ := I.RQ) (h_rq := QB) (gR := gRZ T R I.Z) (hgR := GB)
    (hzero := hzero) (e := I.e)
    (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL) (Tf := I.Tf) (grOf := I.grOf)
    (tagged := (· = cutL .even)) (fam := fam) (mult := mult) (tagIx := I.tagIx) (enc := enc) (H := H) (crd := crd)
    (rowI := rowI) (colI := colI) (blkX := blkXM) (multX := multXM) (liveI := liveI) (encA := encA) (encE := encE)
    (encX := encX)
    (ιA := ιAM) (ML := I.mL) (MR := I.mR) (hexM := ?hexM) (hinjA := ?hinjA) (hinjX := ?hinjX) (hL := ?hL)
    (hR := ?hR) (x₀ := I.x₀) (hO := ?hO) (finite := ?finite) (hL₀ := ?hL₀) (hιA := ?hιA) (hιg := ?hιg)
    (hAdual := ?hAdual) (hXdual := ?hXdual) (hXtr := ?hXtr) (hLdual := ?hLdual) (LB := cutLB T R)
    (hcupM := ?hcupM) (hRQA := ?hRQA) (h_rq_al := ?h_rq_al) (hRQX := ?hRQX) (h_rq_xl := ?h_rq_xl) (hQL := ?hQL)
    (hQR := ?hQR) (hQLl := ?hQLl) (hQRl := ?hQRl) (hAbsQ := ?hAbsQ) (hliveA := ?hliveA)
    (PXf := fun o b c => I.readProjL R (.odd o) b c) (hPXlive := ?hPXlive) (hQPXl := ?hQPXl)
    (htrXL := ?htrXL) (htagIx := ?htagIx) (blkXv := I.blkXv) (h_rq_xblkl := I.toCutRecordCore.h_rq_xblkl)
    (hRQXblk := I.hRQXblk)
    (hmulL := fun o => (I.hmActX o).mulL) (hmulR := fun o => (I.hmActX o).mulR)
    (hcommLR := fun o => (I.hmActX o).commLR) (Im := I.impl) (upar := I.upar)
    (parP := fun y => I.par (.letter y)) (lamL := cutLineParity I.toCutRecordCore) (hU := cutCouponUnitLaws T I R)
    (wIm := I.implDeg) (hIm := I.himplDeg) (Γc := Γc) (hgΓ := ?hgΓ) (hΓt := ?hΓt)
    (frSh := keyFrSh R.L.complexEmbedding crd parS parI PK MFr MTup) (parI := parI)
    (parS := parS) (hpar := hpar) (hpE := fun l j r => hpS (.inr (.inr (.inl (l, j, r)))))
    (blkA := fun g => (I.blkOf g).1) (hblkA := hblkA)
    (hpA := fun l g r => cutSlot_parA I R multPar parI hpS (l, g, r)) (hp0 := hp0) (hpU := hpU) (hΓX := hΓX)
    (hfrL := homogMat_keyFrL R.L.complexEmbedding crd parS parI PK MFr MTup hKS)
    (hfrRL := homogMat_keyFrRL I.tagTr (trXv I.tagTr cutTrXL) R.L.complexEmbedding crd parS parI PK MFr MTup hKS)
    (hplainL := fun sl τ l h => homogMat_keyPlainML R.L.complexEmbedding crd parS parI PK MFr MTup hpar hKS sl τ l h)
    (hBlk := ?hBlk) (hGL := ?hGL)
    (hroot := ?hroot)
    (hCI := ?hCI) (h4C := ?h4C) (w := tableVec RMat (recTagA PΦ (physLetterT T R) RdF PG t₀)) (hf := ?hf)
    (hw := ?hw)
    (htrans10 := ?htrans10) (htrans4 := ?htrans4)
  case hexM => exact hexM
  case hinjA => exact hinjA
  case hinjX => exact hinjX
  case hL => exact hL
  case hR => exact hR
  case hO => exact I.hO
  case finite => exact I.toCutPalData.finiteB
  case hL₀ =>
    exact loopAverage_of_labels I.C I.x₀ (ω_rRealB I.toCutPalData) I.Mk I.hMk I.hpass I.y I.qw I.hqw
      I.toCutRecordCore.hdep_b I.hwt
  case hιA => exact cutIota_invol (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)) I.hιA
  case hιg => exact cutIota_grade (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)) I.grOf I.hιg
  case hAdual => exact cutM_hAdual (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  case hXdual => exact cutM_hXdual (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀) (hσ := hσ) (hGM := hGM)
  case hXtr => exact cutTrXL_dual
  case hLdual => exact I.hLdual
  case hcupM =>
    have hc := cutM_hcupM (trXL := cutTrXL) (Tf := I.Tf) (grOf := I.grOf) (tagIx := I.tagIx) (dflt := dflt)
      (m₀ := m₀) (enc := enc) (encA := encA) (encE := encE) (encX := encX) (hσ := hσ) (hGM := hGM) (hιg := I.hιA)
      (hιgr := I.hιg) (mult := mult) (hXtr := cutTrXL_dual)
    intro x l m s' t hs' ht
    exact hc x l m s' t hs' ht
  case hRQA => exact cutRecord_hRQA T I R
  case h_rq_al => exact cutRecord_hRQAl T I R
  case hRQX => exact I.hRQX
  case h_rq_xl => exact fun o v b c hc => I.toCutRecordCore.h_rq_xl o v b c hc
  case hQL => exact fun o v i r s b c => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).1.symm
  case hQR => exact fun o v i r s b c => (I.hRQm (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).2.symm
  case hQLl => exact fun o v i r s b c => (I.toCutRecordCore.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).1.symm
  case hQRl => exact fun o v i r s b c => (I.toCutRecordCore.h_r_qml (.odd o) (Or.inr ⟨o, rfl⟩) v i r s b c).2.symm
  case hAbsQ => exact cutRecord_hAbsQ T I R
  case hliveA => exact cutM_liveA (physRoles T R) (physLetterT T R) liveX
  case hPXlive => exact fun o b c => cutM_projX (Tf := I.Tf) (hσ := hσ) (hGM := hGM) (b := o) (l := b) (m := c)
  case hQPXl => exact fun o v b c => ⟨(I.h_rq_pl _ v b c).2, (I.h_rq_pl _ v b c).1⟩
  case htrXL => exact cutTrXv_smul I.tagTr
  case htagIx => exact I.htagIx
  case hgΓ => exact cutGammaK_colBlocks I R m₀ hGM τA multPar hGP
  case hΓt => exact cutGammaK_comm_gaugePt I R m₀ hGM τA multPar hGP
  case hBlk => exact fun bw => physLegLaw_blockB I.toCutPalData T R bw
  case hGL =>
    exact physGuardLaws_gauge (T := T) (R := R) (F := BPal) (Pp := I.Pp) (gg := GG) (gR := gRZ T R I.Z)
      (hgR := GB) (hzero := hzero) (rdF := RdF) (tagTr := I.tagTr) (lineR := I.lineR) (trXL := cutTrXL)
      (Tf := I.Tf) (grOf := I.grOf) (tagged := (· = cutL .even)) (fam := fam) (mult := mult) (tagIx := I.tagIx)
      (ptX := PtX) (H := H) (hGRcopy := I.hGRcopy R) (hGRcounit := I.hGRcounit R)
  case hroot =>
    exact physRoot_gauge (T := T) (R := R) (F := BPal) (Pp := I.Pp) (gg := GG) (gR := gRZ T R I.Z)
      (hgR := GB) (hzero := hzero) (rdF := RdF) (H := H) (crd := crd) (Fr := MFr) (tup := MTup) (hFr := rfl)
      (hGRroot := I.hGRroot R)
  case hCI => exact cutRecord_coefInclusion T I R GG hK PPt hPj hQl hQ hUe hGe hJe hAe hJLe
  case h4C => exact fun G => physH4C_gRZB I.toCutPalData T R PΦ G
  case hf => exact cutRecord_tables_entries T I R hRf GG hK hGe hJLc hQ hPGe t₀
  case hw => exact cutRecord_tables_complete T I R GG t₀
  case htrans10 => exact cutRecord_tables_closed T I R GG t₀
  case htrans4 =>
    exact fun E c₁ _ _ _ h => (congrArg (fun M => c₁ * Expr.value (pdim PΦ PL) M E () ())
      (vecMat_tableVec _ (recTagA PΦ (physLetterT T R) RdF PG t₀))).trans h

/-- **Lemma 17.27 at the cut, blocks of type M with matrix units of any parity**: with multiplicity one on the
corners of `A`, face entries with the data of the proof of the lemma (`EntriesInternals`) and its printed conclusions
(`EntriesInternals.Printed`). A first record field carries a graded coherent matrix-unit gauge at the cut
(`exists_cutGaugeMPar_inputs`); a record field covering the numbers of `cutNumsR`, with its section on the range of its
embedding, carries the gauge and the entries of the tables of the assembly; the keyed blocks have constant parity sums
(`cutKeySumsExists`). -/
theorem entries_matrix_parity [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) (hμ : I.μ = 1) :
    ∃ (E : FaceEntries P) (D : EntriesInternals E), D.Printed := by
  -- a graded coherent matrix-unit gauge on a first record field
  obtain ⟨R₁⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  have hσ₁ : Function.Injective (physLetterT T R₁) := (compiledLetterIdx Lf.period).symm.injective
  obtain ⟨V, famA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, τA, multPar, hGM₁, hGP₁⟩ :=
    exists_cutGaugeMPar_inputs T I hμ R₁ hσ₁ I.hTfPar (fun x l m => I.toCutRecordCore.hcupPar R₁ x l m)
  -- the final record field, covering the numbers of the assembly, with its section on the range of its embedding
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T (cutNumsR T I R₁ V) I.htag
    (isAlgebraic_of_mem_cutNumsR T I R₁ V hGM₁.alg)
  obtain ⟨R, hRf⟩ : ∃ R : PhysRecordField P (physCover T (cutNumsR T I R₁ V)),
      ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, R.L.complexEmbedding (R.f z) = z :=
    ⟨R₀.withRange, fun z hz => rangeSection_spec R₀.L.complexEmbedding hz⟩
  have hGR : ∀ z ∈ cutNumsR T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => PhysRecordField.mem_range R (Finset.mem_union_right _ hz)
  have hG : ∀ z ∈ cutNums T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => hGR z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have hGM := cutGaugeM_of_field T I R R₁ V famA rowA colA blkX rowX colX multX liveX πX hGM₁
  have hGP := cutGaugeMPar_of_field T I R R₁ V famA rowA colA blkX rowX colX multX τA multPar hGP₁
  obtain ⟨E, ⟨D⟩⟩ := exists_entriesInternals_cutRecordOdd T I hμ R hRf V famA rowA colA blkX rowX colX multX 0 liveX
    πX hGM τA multPar hGP (cutNums_V T I R₁ V hG) (fun a x w h l m => cutNums_J T I R₁ V hG a x w h l m)
    (cutNums_U T I R₁ V hG) (cutNums_C T I R₁ V hG R) (fun x b c v => cutNums_Q T I R₁ V hG x b c v)
    (fun x => hGR _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ x)))))
    (fun x l m i j => hGR _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
        mem_entrySet _ i j⟩⟩⟩)))
    (fun parI h0 hS => cutKeySumsExists T I hμ R V famA rowA colA blkX rowX colX multX 0 liveX πX hGM τA multPar
      hGP parI h0 hS)
  exact ⟨E, D, D.printed⟩

end OddAssembly

end SymPlGH.Paper.Section17
