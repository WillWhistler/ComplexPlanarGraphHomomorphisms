module

public import SymPlGH.Paper.Section17NumberFieldScheme
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyProof

/-!
# Lemma 17.29 at the records assembly at the cut

The arrays of the fibre tables at the cut, in the gauge of the assembly, are the complex arrays of Lemma 17.29: the
records of the compiled expressions of the inputs over them are means of readings over the face labels
(`nonempty_faceEntries_cutRecord`, second part), with the tags of the readers completed to the identity at one tag
(`recTagA`, the records unchanged by `taggedValue_recTagA`). So Lemma 17.29 holds at them
(`one_number_field_cutRecord`), with no premise beyond the inputs of the assembly.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord


open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity ZChart recordZPalette recordZCodeOps recordZLetterBends)
open SymPlGH.Evaluation.Odd.Overlap.ShiftClock (algNum mem_algNum star_mem_algNum)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

namespace Ribbon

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

open scoped Notation.BPal_QB_etc Notation.BOps SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q
  Notation.PSig_2 Notation.KR Notation.GG_PΦ Notation.PG_RMat_etc Notation.MFr_MTup

/-- **Lemma 17.29 (one number field) at the records assembly at the cut**, with the inputs of
`nonempty_faceEntries_cutRecord`: the arrays of the fibre tables at the cut in the gauge (the coupon matrices
`recMat` and the tags `recTagA`, whose operators at each position sum to the identity, `cutRecord_tables_complete`)
can be replaced by algebraic arrays such that (a) the tags at each position still sum to the identity and each tag
equal to its conjugate transpose stays so; (b) every polynomial identity with algebraic coefficients in the entries
and their conjugates is kept; (c) the table `F` of every input (the record of its compiled expression, a mean of
readings over the face labels, `RecordsMeans`) computed with the new arrays is a multiple of the same table computed
with the old ones, by a number that may be zero and is not zero for the inputs of a given finite list whose table is
not zero; (e) every relation `κ₁ · value = κ₂` with algebraic `κ₁`, `κ₂` is kept. -/
theorem one_number_field_cutRecord [NeZero Lf.period] (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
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
    (hPK : ∀ x (l m : I.J₀), EntriesIn KR (I.Rg.map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ l m))
    (t₀ : Fin I.D) (keep : List NonemptyConnectedPublicGraphInput)
    (hkeep : ∀ G ∈ keep, ∃ z, SymPlGH.Paper.Section17.recordTable (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) I.D (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
        (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c))
          (gRZ T R I.Z) fun c h => (GB c h).mem)
        (rootScale I.J₀ (physRoles T R)))
      (recTagA (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) t₀) (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) I.D z ≠ 0) :
    ∃ w : TableCoord (physTables T R).signature (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) I.D → ℂ,
      (∀ s, IsAlgebraic ℚ (w s)) ∧
      -- (a)
      (∀ a, ∑ i, vecTag w a i = 1) ∧
      (∀ a i, ((recTagA (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) t₀) a i)ᴴ = (recTagA (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) t₀) a i → (vecTag w a i)ᴴ = vecTag w a i) ∧
      -- (b)
      (∀ Pp : MvPolynomial (TableCoord (physTables T R).signature (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) I.D ⊕
          TableCoord (physTables T R).signature (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) I.D) ℂ, SymPlGH.Paper.Section17.AlgPoly Pp →
        SymPlGH.Paper.Section17.evc (tableVec (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
        (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c))
          (gRZ T R I.Z) fun c h => (GB c h).mem)
        (rootScale I.J₀ (physRoles T R))) (recTagA (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) t₀)) Pp = 0 → SymPlGH.Paper.Section17.evc w Pp = 0) ∧
      -- (c) at the table `F` of every input
      (∀ G : NonemptyConnectedPublicGraphInput, ∃ μ : ℂ, (G ∈ keep → μ ≠ 0) ∧ ∀ z,
        SymPlGH.Paper.Section17.recordTable (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) I.D (vecMat w) (vecTag w) (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) I.D z =
          μ * SymPlGH.Paper.Section17.recordTable (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) I.D (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
        (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c))
          (gRZ T R I.Z) fun c h => (GB c h).mem)
        (rootScale I.J₀ (physRoles T R))) (recTagA (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) t₀) (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) I.D z) ∧
      -- (e)
      (∀ (ex : SymPlGH.Evaluation.Odd.Record.Expr (physTables T R).signature [] []) (κ₁ κ₂ : ℂ), IsAlgebraic ℚ κ₁ →
        IsAlgebraic ℚ κ₂ → κ₁ * SymPlGH.Evaluation.Odd.Record.Expr.value (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
        (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c))
          (gRZ T R I.Z) fun c h => (GB c h).mem)
        (rootScale I.J₀ (physRoles T R))) ex () () = κ₂ →
        κ₁ * SymPlGH.Evaluation.Odd.Record.Expr.value (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) (vecMat w) ex () () = κ₂) := by
  obtain ⟨-, hE⟩ := nonempty_faceEntries_cutRecord T I hμ hπ R hRf V famA rowA colA blkX rowX colX multX m₀ liveX πX
    hGM hVK hJK hUK hGK hQK hSK hPK
  have hPi : ∀ x b c, (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) x b c * (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) x b c = (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) x b c := fun x b c =>
    gauge_map_idem I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c (I.hRPidem x b c)
  have hRP : ∀ x t b c, (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) x t b c * (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) x b c = (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) x t b c ∧
      (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) x b c * (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) x t b c = (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) x t b c :=
    fun x t b c => codeCompOf_gauge_absorb I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c
      ⟨I.RQ x, (QB x).mem⟩ (I.e t) (I.hRQP x t b c)
  have hE' : SymPlGH.Paper.Section17Scheme.RecordsMeans (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) I.e (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
        (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c))
          (gRZ T R I.Z) fun c h => (GB c h).mem)
        (rootScale I.J₀ (physRoles T R)))
      (recTagA (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) t₀) (fun G => (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) := by
    intro G
    have h := hE G
    have heq : (fun (z : Fin (tagCount (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) → Fin I.D) => tupleTagged (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) (fun ℓ => taggedValue (fun _ => I.D) (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
        (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c))
          (gRZ T R I.Z) fun c h => (GB c h).mem)
        (rootScale I.J₀ (physRoles T R))) (recTagA (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) t₀) (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) ℓ () ()) z) =
        (fun (z : Fin (tagCount (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) → Fin I.D) => tupleTagged (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) (fun ℓ => taggedValue (fun _ => I.D) (pdim (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) PL) (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
        (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c))
          (gRZ T R I.Z) fun c h => (GB c h).mem)
        (rootScale I.J₀ (physRoles T R)))
          (recTag (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v))) (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) ℓ () ()) z) :=
      funext fun z => congrArg (fun f => tupleTagged (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) f z) (funext fun ℓ =>
        congrFun (congrFun (taggedValue_recTagA I.toCutPalData T R (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) t₀ hPi hRP (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G)) ℓ) ()) ())
    rw [heq]
    exact h
  have hC : ∀ a, ∑ i, (recTagA (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) t₀) a i = 1 := fun a => by
    have h := cutRecord_tables_complete T I R (FibreGauge.ofLetters I.Rg V hGM.unitary) t₀ a
    rwa [vecTag_tableVec] at h
  exact SymPlGH.Paper.Section17Scheme.one_number_field_records (recMat (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R)
        (couponGen (F := cutPalB I.toCutPalData) (physLetterT T R) (fun c => RoleParity (physRoleOf T R c))
          (gRZ T R I.Z) fun c h => (GB c h).mem)
        (rootScale I.J₀ (physRoles T R))) (recTagA (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))) (physLetterT T R) (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
          codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) ⟨I.RQ x, (QB x).mem⟩ b c (I.e v)) (fun (x : Fin (physTables T R).letters) (b c : I.J₀) =>
          (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hGM.unitary))).map ⟨I.RP x, I.toCutPalData.RP_memB x⟩ b c) t₀) hC
    (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C) I.e I.x₀ I.hO.gauge I.toCutPalData.finiteB
    (loopAverage_gauge _ I.Pp (FibreGauge.ofLetters I.Rg V hGM.unitary) I.C (loopAverage_of_labels I.C I.x₀ (ω_rRealB I.toCutPalData) I.Mk I.hMk
      I.hpass I.y I.qw I.hqw I.toCutRecordCore.hdep_b I.hwt))
    (fun G => (compiledExprOf (physRoles T R) Lf.toPeriodicLift.period_pos physCollect (physCode G))) hE' keep hkeep

end Assembly

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
