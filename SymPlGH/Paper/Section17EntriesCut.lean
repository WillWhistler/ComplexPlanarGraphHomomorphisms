module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyProof
public import SymPlGH.Paper.Section17EntriesCutM

/-!
# Lemma 17.27 at the cut, blocks of type M with even matrix units

With multiplicity one on the corners of `A` and even matrix units, the face entries of the records assembly at the cut
carry the data of the proof of Lemma 17.27 (`exists_entriesInternals_cutAssemblyM`, from
`exists_entriesInternals_cutRecord`): the index parities are zero, so every move is homogeneous.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

/-- **The typed record evaluation from the inputs at the cut and a coherent matrix-unit gauge on the record field**,
with the data of the proof of Lemma 17.27: when the embedding of the record field reaches the entries of the
gauge, of the tensor maps of the
fibre on the suffixes of the words of the atoms, of the fibres of the joinings, of the unitors of the letters and of
the coupon maps at refined tags, of the components of the controlled projectors and of the fibres of the read
projections, and the scales of the controlled projectors, and its section is a section on the range of its embedding
(`hRf`), the physical record tables have a typed record evaluation with its entries at the face labels
(`nonempty_faceEntries_cutM`), with the data of the proof of Lemma 17.27 (`exists_entriesInternals_cutM`). This
is the case
of blocks of type M, with multiplicity one on the corners of `A` (`hμ`), and even matrix units (`hπ`), where the edge
carries the units without a sign (`CutRecordCore.hmEdge_even`). -/
theorem exists_entriesInternals_cutRecord [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) (hμ : I.μ = 1) (hπ : ∀ i p, I.upar i p = 0) {extra : Finset ℂ}
    (R : PhysRecordField P (physCover T extra))
    (hRf : ∀ z ∈ KR, R.L.complexEmbedding (R.f z) = z)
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
    (hVK : ∀ y l m, EntriesIn KR (V y l m))
    (hJK : ∀ (a : Fin (PSig).coupons) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a ∨ (x :: w) <:+ (PSig).output a) → ∀ l m : I.J₀,
      EntriesIn KR (I.Rg.J (.letter (PL x)) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.J (ofList PL [x]) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.map (appInv (F := BPal) PL [x] w) l m))
    (hUK : ∀ (x : Fin (physTables T R).letters) (l m : I.J₀),
      EntriesIn KR (I.Rg.map ⟨_, mem_unitR_symm (.letter (PL x))⟩ l m) ∧
        EntriesIn KR (I.Rg.map ⟨_, mem_unitR' (.letter (PL x))⟩ l m))
    (hGK : ∀ c h (l m : I.J₀), EntriesIn KR (I.Rg.map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ l m))
    (hQK : ∀ x (b c : I.J₀) (v : Fin I.D), EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)))
    (hSK : ∀ x, I.rqScale x ∈ KR)
    (hPK : ∀ x (l m : I.J₀), EntriesIn KR (I.Rg.map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ l m)) :
    ∃ E : FaceEntries P, Nonempty (EntriesInternals E) := by
  have : Nonempty I.J₀ := ⟨I.x₀⟩
  have hσ : Function.Injective (physLetterT T R) := (compiledLetterIdx Lf.period).symm.injective
  have hK : ∀ z ∈ KR, star z ∈ KR := fun z hz => PhysRecordField.star_mem_range R hz
  have hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := BPal) (0 : Mat (BPal).dim X Y) :=
    rReal_zero_cutPalB I.toCutPalData
  -- the data of the coordinates from the gauge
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
  -- the index slots at the cut
  have hexM := cutM_hexM (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  have hinjA := cutM_hinjA (Tf := I.Tf) (dflt := dflt) (hGM := hGM)
  have hinjX := cutM_hinjX (Tf := I.Tf) (tagIx := I.tagIx) (m₀ := m₀) (hσ := hσ) (hGM := hGM)
  have hL := cutM_hL (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  have hR := cutM_hR (Tf := I.Tf) (tagIx := I.tagIx) (dflt := dflt) (m₀ := m₀) (hσ := hσ) (hsub := I.hsub)
    (hGM := hGM)
  -- the encodings of the strands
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
    (hcommLR := fun o => (I.hmActX o).commLR) (Im := I.impl) (upar := fun _ _ => 0)
    (parP := fun _ _ _ _ => 0) (lamL := fun _ _ => 0) (hU := ?hU) (wIm := fun _ _ => 0)
    (hIm := fun _ _ _ _ h => absurd (add_zero (0 : ZMod 2)).symm h) (Γc := fun _ _ => 0) (hgΓ := ?hgΓ)
    (hΓt := ?hΓt) (frSh := fun _ _ _ => 0) (parI := fun _ => 0) (parS := fun _ => 0) (hpar := fun _ _ => rfl)
    (hpE := fun _ _ _ => rfl) (blkA := fun g => (I.blkOf g).1) (hblkA := ?hblkA)
    (hpA := fun _ _ _ => rfl) (hp0 := rfl) (hpU := fun _ _ => rfl)
    (hΓX := fun _ _ => by simp) (hfrL := fun _ _ _ _ _ _ _ _ => by simp) (hfrRL := fun _ _ _ _ _ _ _ => by simp)
    (hplainL := fun _ _ _ _ _ _ => by simp) (hBlk := ?hBlk) (hGL := ?hGL)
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
  case hgΓ =>
    intro x a b
    have g0 : ∀ {m : Type} [Fintype m] [DecidableEq m], SymPlGH.Algebra.Super.gradingOp (fun _ : m => (0 : ZMod 2)) =
        1 := by
      intro m _ _
      simp only [SymPlGH.Algebra.Super.gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one]
    rw [g0, Matrix.mul_one, (FibreGauge.U_unitary GG _ a b).2]
    show 1 = (letterCol PΦ (someL (physLetterT T R)) x a b)ᴴ * SymPlGH.Algebra.Super.gradingOp (fun _ => 0) *
      letterCol PΦ (someL (physLetterT T R)) x a b
    rw [g0, letterCol_conj_one]
  case hΓt =>
    intro x v
    simp only [SymPlGH.Algebra.Super.gradingOp, SymPlGH.Algebra.Super.sgn_zero, Matrix.diagonal_one,
      Matrix.one_mul, Matrix.mul_one]
  case hU =>
    refine CouponUnitLaws.of_even T R BPal I.Pp (gRZ T R I.Z) GB I.mL I.mR ?_
    exact ⟨fun h a c i p q => ⟨(I.hmCopy R h i p q a c).2.1, (I.hmCopy R h i p q a c).2.2⟩,
      fun b h a c i p q => I.hmSplit R b h i p q a c, fun b h a c i p q => I.hmCup R b h i p q a c,
      fun b h a c i p q => I.hmCap R b h i p q a c,
      fun b h a c i p q => I.toCutRecordCore.hmEdge_even hπ R b h i p q a c,
      fun r h a c i p q => by
        have e := I.hmEvenField R r h i p q a c; simp only [I.toCutRecordCore.parPow_even hπ,
            Matrix.one_mul] at e; exact e,
      fun r b h a c i p q => by
        have e := I.hmOddField R r b h i p q a c; simp only [I.toCutRecordCore.parPow_even hπ,
            Matrix.one_mul] at e; exact e,
      fun r b h a c i p q => by
        have e := I.hmOddLeaf R r b h i p q a c; simp only [I.toCutRecordCore.parPow_even hπ,
            Matrix.one_mul] at e; exact e, fun bw h a c i p q => I.hmBlock R bw h i p q a c,
      fun ℓ b h a c i p q => by
        have e := I.hmExch R ℓ b h i p q a c; simp only [I.toCutRecordCore.parPow_even hπ,
            Matrix.one_mul] at e; exact e⟩
  case hblkA =>
    intro t
    obtain ⟨⟨⟨l, m⟩, c⟩, rfl⟩ := (totEquiv PΦ PL ((physRoles T R).letter .even)).surjective t
    rw [coreT_totEquiv]
    simp only [blkXM, fam, ιAM]
    rw [congrFun (congrFun (congrFun (mergeAX_A (physRoles T R) (physLetterT T R)
        (fun l m c => I.blkOf (famA l m c)) blkX _) l) m) c,
      congrFun (congrFun (congrFun (cutFam_A (physRoles T R) (physLetterT T R) famA dflt) l) m) c,
      cutIota_A (physRoles T R) (physLetterT T R) (I.ιA (cutL .even)), I.hιblk]
    rfl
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


/-- **The records assembly at the cut on blocks of type M with even matrix units, with the entries at the face
labels**: with multiplicity one on the corners of `A`, a first record field carries a coherent
matrix-unit gauge at the cut (`CutGaugeMExists`); a record field covering the numbers of `cutNumsR`, all algebraic
(`isAlgebraic_of_mem_cutNumsR`), exists, and with its section taken on the range of its embedding it carries the gauge
(`cutGaugeM_of_field`) and the entries of the finitely many tables of the assembly; so the physical record tables have
face entries with the data of the proof of Lemma 17.27 (`exists_entriesInternals_cutRecord`). -/
theorem exists_entriesInternals_cutAssemblyM (hM : CutGaugeMExists) [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ : I.μ = 1) (hπ : ∀ i p, I.upar i p =
      0) : ∃ E : FaceEntries P, Nonempty (EntriesInternals E) := by
  have hMA : I.M (cutL .even) = I.B * I.B := by rw [I.hMA, hμ, Nat.mul_one]
  -- a coherent matrix-unit gauge on a first record field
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
    hM (physRoles T R₁) I.Pp (physLetterT T R₁) (cutLB T R₁) I.mL I.mR (I.Tf (cutL .even))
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
  exact exists_entriesInternals_cutRecord T I hμ hπ R hRf V famA rowA colA blkX rowX colX multX 0 liveX πX
    (cutGaugeM_of_field T I R R₁ V famA rowA colA blkX rowX colX multX liveX πX hGM₁) (cutNums_V T I R₁ V hG)
    (fun a x w h l m => cutNums_J T I R₁ V hG a x w h l m) (cutNums_U T I R₁ V hG) (cutNums_C T I R₁ V hG R)
    (fun x b c v => cutNums_Q T I R₁ V hG x b c v)
    (fun x => hGR _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ x)))))
    (fun x l m i j => hGR _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
        mem_entrySet _ i j⟩⟩⟩)))

end Assembly

end SymPlGH.Paper.Section17
