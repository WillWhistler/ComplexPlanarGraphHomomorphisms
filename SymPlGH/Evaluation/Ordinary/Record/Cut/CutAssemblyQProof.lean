module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQLive
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyProof
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The records assembly at the cut on blocks of type Q

From the inputs at the cut (`CutRecordInputs`) on a record field whose section is a section on the range of its
embedding, a unitary gauge `V` of the letters of the fibre whose entries the embedding reaches, together with those of
the tensor maps of the fibre on the suffixes of the words of the atoms, of the joinings and the coupon maps, of the
components of the controlled projectors and of the fibres of the read projections, and with the data of type Q on the
gauged fibre (`CutQCoords`, `CutQSplit`, `CutQTables`), the physical record tables have a typed record evaluation
(`nonempty_faceEntries_cutRecordQ`). The facts shared with type M are those of the assembly of type M: the fibre is one
of the palette of the assembly (`cutPalB`), with finitely many rays (`CutPalData.finiteB`), the loop average of its
labels (`loopAverage_of_labels`), the supports of the readers absorbing the readers (`cutRecord_hAbsQ`), the legs of the
blocks (`physLegLaw_blockB`), the value identity of the fibre tables (`physH4C_gRZB`); the tags of the fibre tables are
the components of the readers, with the rest of the identity at one tag (`recTagA`), their entries lie in the range of
the embedding (`cutRecord_tables_entries`), they resolve the identity (`cutRecord_tables_complete`) and on closed
expressions give the values of the components (`cutRecord_tables_closed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

section AssemblyQ

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz CutQTables.nzR CutQTables.nzT

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}

open scoped Notation.BPal_QB_etc Notation.BOps SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q
  Notation.PSig_2 Notation.KR

set_option hygiene false in
local notation "GG" => (FibreGauge.ofLetters I.Rg V hV)

set_option hygiene false in
local notation "PΦ" => (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hV)))

set_option hygiene false in
local notation "PC" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hV) I.C)

set_option hygiene false in
local notation "RdF" =>
  (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
    codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hV) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v))

set_option hygiene false in
local notation "PG" =>
  (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
    (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hV))).map
      ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c)

set_option hygiene false in
local notation "RMat" =>
  (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hV))) (physLetterT T R)
    (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) (gRZ T R I.Z)
      fun c h => (GB c h).mem)
    (rootScale I.J₀ (physRoles T R)))

/-- **The typed record evaluation of type Q from the inputs at the cut** (Lemma 17.27 **Q**): on a record field
whose section is a section on the range of its embedding (`hRf`), for a unitary gauge `V` of the letters of the fibre
whose entries the embedding reaches (`hVK`), as it reaches those of the joinings along the suffixes of the words of the
atoms (`hJK`), of the coupon maps at refined tags (`hGK`), of the components of the controlled projectors (`hQK`) and
of the fibres of the read projections (`hPK`), the coordinates `C`, the bit split `S` and the tables `Tb` of type Q on
the gauged fibre give a typed record evaluation of the physical record tables (`nonempty_faceEntries_cutQ`), with
the facts of the fibre tables shared with type M. -/
theorem nonempty_faceEntries_cutRecordQ [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
    (I : CutRecordInputs T) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (hRf : ∀ z ∈ KR, R.L.complexEmbedding (R.f z) = z)
    (V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ)
    (hV : ∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1)
    (hVK : ∀ y l m, EntriesIn KR (V y l m))
    (hJK : ∀ (a : Fin (PSig).coupons) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a ∨ (x :: w) <:+ (PSig).output a) → ∀ l m : I.J₀,
      EntriesIn KR (I.Rg.J (.letter (PL x)) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.J (ofList PL [x]) (ofList PL w) l m) ∧
        EntriesIn KR (I.Rg.map (appInv (F := BPal) PL [x] w) l m))
    (hGK : ∀ c h (l m : I.J₀), EntriesIn KR (I.Rg.map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ l m))
    (hQK : ∀ x (b c : I.J₀) (v : Fin I.D), EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)))
    (hPK : ∀ x (l m : I.J₀), EntriesIn KR (I.Rg.map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ l m))
    {C : CutQCoords T R BPal I.Pp GG (cutLB T R) (D := I.D)}
    {S : CutQSplit T R BPal I.Pp GG I.C BOps I.hO I.toCutPalData.RQl QBl I.RQ QB (gRZ T R I.Z) GB
      (rReal_zero_cutPalB I.toCutPalData) I.e I.tagTr I.lineR C}
    (Tb : CutQTables T R BPal I.Pp GG I.C BOps I.hO I.toCutPalData.RQl QBl I.RQ QB (gRZ T R I.Z) GB
      (rReal_zero_cutPalB I.toCutPalData) I.e I.tagTr I.lineR S) :
    Nonempty (FaceEntries P) := by
  have : Nonempty I.J₀ := ⟨I.x₀⟩
  have hK : ∀ z ∈ KR, star z ∈ KR := fun z hz => PhysRecordField.star_mem_range R hz
  -- the entries of the gauged fibre lie in the range of the embedding
  have hQ : ∀ x b c i, EntriesIn KR (codeCompOf PC ⟨I.RQ x, (QB x).mem⟩ b c i) := fun x b c i =>
    codeCompOf_gauge_entriesIn I.C hK V hV hVK _ b c i
      ((congrArg (fun j => EntriesIn KR (codeCompOf I.C ⟨I.RQ x, (QB x).mem⟩ b c j))
        (I.e.apply_symm_apply i)).mp (hQK x b c (I.e.symm i)))
  have hPGe : ∀ x b c, EntriesIn KR (PG x b c) := fun x b c =>
    gauge_map_entriesIn I.Rg V hV hK hVK _ b c (hPK x b c)
  have hGe : ∀ c h b d, EntriesIn KR ((PΦ).map ⟨gRZ T R I.Z c h, (GB c h).mem⟩ b d) := fun c h b d =>
    gauge_map_entriesIn I.Rg V hV hK hVK _ b d (hGK c h b d)
  have hJLc : ∀ (k : Fin (physTables T R).signature.coupons) (x : Fin (physTables T R).letters)
      (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (physTables T R).signature.input k ∨ (x :: w) <:+ (physTables T R).signature.output k) →
      ∀ b c : I.J₀, EntriesIn KR ((PΦ).J (.letter (PL x)) (ofList PL w) b c) := fun k x w h b c =>
    gauge_J_entriesIn I.Rg V hV hK hVK _ _ b c (hJK (Fin.castAdd _ k) x w
      (h.imp (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_input_coupon _ k)).mpr h')
        (fun h' => (congrArg (fun u => (x :: w) <:+ u) (withReaders_output_coupon _ k)).mpr h')) b c).1
  -- the tag of the tables carrying the rest of the read projections
  let t₀ : Fin I.D := ⟨0, Nat.pos_of_ne_zero (NeZero.ne _)⟩
  exact nonempty_faceEntries_cutQ T R BPal I.Pp GG I.C BOps I.hO I.toCutPalData.RQl QBl I.RQ QB (gRZ T R I.Z) GB
    (rReal_zero_cutPalB I.toCutPalData) I.e I.tagTr I.lineR (C := C) (S := S) (Tb := Tb) (x₀ := I.x₀)
    (finite := I.toCutPalData.finiteB)
    (hL₀ := loopAverage_of_labels I.C I.x₀ (ω_rRealB I.toCutPalData) I.Mk I.hMk I.hpass I.y I.qw I.hqw
      I.toCutRecordCore.hdep_b I.hwt)
    (hAbsQ := cutRecord_hAbsQ T I R) (hBlk := fun bw => physLegLaw_blockB I.toCutPalData T R bw)
    (h4C := fun G => physH4C_gRZB I.toCutPalData T R PΦ G) (w := tableVec RMat (recTagA PΦ (physLetterT T R) RdF PG t₀))
    (hf := cutRecord_tables_entries T I R hRf GG hK hGe hJLc hQ hPGe t₀) (hw := cutRecord_tables_complete T I R GG t₀)
    (htrans10 := cutRecord_tables_closed T I R GG t₀)
    (htrans4 := fun E c₁ _ _ _ h => (congrArg (fun M => c₁ * Expr.value (pdim PΦ PL) M E () ())
      (vecMat_tableVec _ (recTagA PΦ (physLetterT T R) RdF PG t₀))).trans h)

end AssemblyQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
