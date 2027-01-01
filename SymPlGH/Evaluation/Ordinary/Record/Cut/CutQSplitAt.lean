module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQEpsC
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitPhaseC
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsSecA
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsCutBlockSecs
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The bit split of type Q of the fibre family at the cut

The coordinates restrict to the read projections, at the blocks of type Q (Lemmas 17.26 and 17.27).

At the coordinates of type Q of a coherent matrix-unit gauge of type Q (`cutQCoordsOf`), take the sectors `qSecQ` of
the typed `X` and `qSecA` of `A`, the sector vectors `epsOfA qSecA` of the nonzero bit blocks and the sector vectors
`εCut` read off the configurations: the tags at the ports and at the readers of `A`, zero at the root, and at a
collected block the first tag at the label plus the line bit of the block (`cutQεC`). The port laws of the atoms at
`qSecQ + qSecA` (`cutQ_hX`), the totals of the bit blocks (`cutQ_hpar`), the fibre laws (`cutQ_hfib`), the reading of
the tags (`cutQ_hΨc`, `cutQ_hΨp`), the entries (`cutQ_hK`) and the sector vectors (`cutQ_hεC_abs` with
`CutGaugeQ.blockSecs_of_laws`) give the bit split of type Q of the fibre family at the cut (`cutQSplitAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.Algebra.Super (gradingOp)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section CutQSplitAt

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  [NeZero Lf.period] {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} (I : CutRecordCore T)
  {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {K₀ : ℕ} [NeZero K₀]
  {V : ∀ (y : PLetter Lf.period) (l m : I.J₀), Matrix (I.Rg.Idx (.letter y) l m) (I.Rg.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → I.Gy (cutL .even)}
  {multA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin 2}
  {rowA colA : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL .even)) l m → Fin I.B}
  {blkX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → I.Blk × I.Blk}
  {rowX colX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin I.B}
  {multX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Fin (2 * (2 * (2 * K₀)))}
  {liveX : ∀ (b : Bool) (l m : I.J₀), I.Rg.Idx (.letter (cutL (.odd b))) l m → Bool}
  {πX : ∀ l m : I.J₀, I.Rg.Idx (.letter (cutL (.odd true))) l m ≃ I.Rg.Idx (.letter (cutL (.odd false))) m l}
  {lA GrA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : I.J₀), Matrix (I.Rg.Idx (.letter (cutL (.odd b))) l m)
    (I.Rg.Idx (.letter (cutL (.odd b))) l m) ℂ}

variable (hQ : CutGaugeQ (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX
    multX liveX πX lA GrA lX rX GrX (qMultStd K₀))
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m)

variable {Dp : ℕ} (C₀ : CodeFibre I.Pp.fibre Dp) (O : CodeOps (cutPalB I.toCutPalData)) (hO : OpsLiteral C₀ O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
    (.letter (someL (physLetterT T R) x)) (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := cutPalB I.toCutPalData) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB I.toCutPalData).dim
    (.letter (someL (physLetterT T R) x)) (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := cutPalB I.toCutPalData) (RQ x))
  (hzero : ∀ X Y : Word (PLetter Lf.period),
    RReal (F := cutPalB I.toCutPalData) (0 : Mat (cutPalB I.toCutPalData).dim X Y))
  (e : Fin I.D ≃ Fin Dp)

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.BF
  Notation.GG_3 Notation.PΦ_3

set_option hygiene false in
local notation "PC" => (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) C₀)

open scoped Notation.PSig_2 Notation.CC_2 Notation.HS

set_option hygiene false in
local notation "QSQ" => (hQ.qSecQ PRo PσL hlA2 hlX2 HS)

set_option hygiene false in
local notation "QSA" => (hQ.qSecA PRo PσL hlA2 hlX2 HS)

open scoped Notation.PEx SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam_2

set_option hygiene false in
local notation "PFL" G:max t:max =>
  (liveFam (fullCoords (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hQ.unitary)))
      (someL (physLetterT T R))) (cutQCoordsOf I R hQ hlA2 hlX2).live
    (inp := fun a : RefAtom (withReaders (physTables T R).signature) =>
      (withReaders (physTables T R).signature).input a.1)
    (out := fun a => (withReaders (physTables T R).signature).output a.1) (PFam G t))

set_option hygiene false in
local notation "RdF" => (fun (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀) =>
  codeCompOf (CodeFibre.gauge I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) C₀) ⟨RQ x, (h_rq x).mem⟩ b c (e v))

set_option hygiene false in
local notation "FamR" => (physFam T R (cutPalB I.toCutPalData) (gRZ T R I.toCutPalData.Z)
  (gRZ_rRealB I.toCutPalData T R) (PlainPalette.fibre (I.Pp.gauge (FibreGauge.ofLetters I.Rg V hQ.unitary))) RdF)

variable (tg : Fin I.D → I.Gy (cutL .even))
  (uC : Fin (PSig).coupons → Config I.D → I.J₀ → I.J₀ → Fin 2 × Fin 2)

open scoped Notation.SA_STEP

/-- **The sector at the output `A` of a collected block at the cut**: that of the first tag at the label plus the line
bit of the block. -/
def cutQBlkSec : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → Config I.D → I.J₀ → I.J₀ → Fin 2 :=
  fun w τ b c => (SA) τ.1 b + (uC (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w))) τ b c).1

/-- **The sector vectors read off the configurations at the cut** (`εCut`): the tags at the ports and at the readers
of `A`, zero at the root, `cutQBlkSec` at the output of a collected block. -/
def cutQεC (k : Fin (PSig).coupons) (τ : Config I.D) (b c : I.J₀) : SecAtom PRo (k, qNoRefs) :=
  CutGaugeQ.εCut PRo (soCut (SA) (STEP) (fun _ _ _ => 0) (fun τ b _ => (SA) τ.1 b)
      (cutQBlkSec I R (V := V) (famA := famA) tg uC) (physRoleOf T R))
    (siCut (SA) I.lineR (fun τ b _ => (SA) τ.1 b) (physRoleOf T R)) k τ b c

variable (qL qR : LetterOps (Rg := I.Rg))
  (Ggen : Bool → ∀ x : Fin (physTables T R).letters, Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
  (Γ Γc γ : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
  (gl : Fin (physTables T R).letters → I.J₀ → ZMod 2)
  (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
  (rS : Fin (physTables T R).letters → Bool)
  (uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin I.D) → RefAtom PSig → I.J₀ → I.J₀ →
    Fin 2 × Fin 2)

/-- **The port laws of the atoms at the summed sectors at the cut** (the premises of `cutQ_hX` at
`qSecQ + qSecA`): the generators in the gauge, the unit laws of the plain roles, the reader commutation and the port
laws of the roles with a twisted generator. -/
structure CutQPortLaws : Prop where
  hcolG : ∀ Q x a b, colBlocks PΦ PL (Ggen Q) x a b =
    (GG).U (.letter (PL x)) a b * cond Q qR qL (PL x) () 0 0 a b * ((GG).U (.letter (PL x)) a b)ᴴ
  hroot : UnitLawRoot T I.Pp qL qR
  hcounit : UnitLawCounit T I.Pp qL qR
  hcopy : UnitLawCopy T I.Pp qL qR
  hsplit : UnitLawSplit T I.Pp qL qR
  hcup : UnitLawCup T I.Pp qL qR
  hcap : UnitLawCap T I.Pp qL qR
  hGl : ∀ Q x s s', Ggen Q x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s'
  hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) Ggen
    (fun x => gradingOp (Γc x)) fun x => physPj T R BF PΦ PC RQℓ hRQℓ e z x t'
  hLG : LiveGens (fullCoords PΦ PL) Ggen (fun x => gradingOp (Γc x)) (CC).live (CC).Cq
    (fun x t => (QSQ) x t + (QSA) x t) rS
  hrdG : ∀ (z : List (Fin I.D)) (x : Fin (physTables T R).letters) (r : TagRefs) (b d : I.J₀) (Q : Bool),
    GSHolds PΦ PL Ggen (fun x => gradingOp (Γc x)) (FamR z (Fin.natAdd _ x, r) b d) (.comm Q Q 0 false 0 0)
  htw : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) (b d : I.J₀)
    (c : Fin (physTables T R).signature.coupons) (r : TagRefs), ¬ PlainBitRole (physRoleOf T R c) →
    ∀ rl ∈ roleRels PRo (uEt G t (Fin.castAdd _ c, r) b d) (physRoleOf T R c),
      KHolds (CC).Cq (fun x t => (QSQ) x t + (QSA) x t) rS ((PFL G t) (Fin.castAdd _ c, r) b d) rl

/-- **The totals of the bit blocks at the cut** (the premises of `cutQ_hpar`): the grading `Γ` is the grading `Γc` of
the carriers plus the grade `γ` of the first label (`gl`), trivial off the lines and stepping the labels along them,
commuting with the reader projectors and with the atoms through the Kronecker forms, and the carriers keep the live
coordinates. -/
structure CutQParLaws : Prop where
  hs : ∀ x t, Γ x t = Γc x t + γ x t
  hγ : ∀ x t, γ x t = gl x (coordLabels PΦ PL x t).1
  hgl0 : ∀ x, physLst T R I.lineR x = none → gl x = fun _ => 0
  hl : ∀ x t (π : Equiv.Perm I.J₀), physLst T R I.lineR x = some π →
    (coordLabels PΦ PL x t).2 = π (coordLabels PΦ PL x t).1
  hΓP : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) x t, gradingOp (Γ x) * physPj T R BF PΦ PC RQℓ hRQℓ e z x t =
    physPj T R BF PΦ PC RQℓ hRQℓ e z x t * gradingOp (Γ x)
  hΨF : ∀ (z : List (Fin I.D)) (a : RefAtom PSig) (b d : I.J₀),
    (kronAt PΦ PL ((PSig).output a.1) b d)ᴴ * posOp ((PSig).output a.1) (gradFam Γ) *
        kronAt PΦ PL ((PSig).output a.1) b d * FamR z a b d =
      FamR z a b d * ((kronAt PΦ PL ((PSig).input a.1) b d)ᴴ * posOp ((PSig).input a.1) (gradFam Γ) *
        kronAt PΦ PL ((PSig).input a.1) b d)
  hzc : ∀ x t s, gradingOp (Γc x) (liveEmb (fullCoords PΦ PL) (CC).live x t) s ≠ 0 →
    ∃ t', liveEmb (fullCoords PΦ PL) (CC).live x t' = s

/-- **The fibre laws at the cut** (the premises of `cutQ_hfib`): the reader projectors are the projectors `Pt` of the
tags (`hPj`), which step the labels as the laws prescribe (`hin`, `hout`, `hio`), and the components of the readers of
the sort letters vanish off the steps of their tags (`hrd`). -/
structure CutQFibLaws : Prop where
  hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D), physPj T R BF PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z)
  hin : ∀ k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀), isGuardedRole k = true →
    ∀ (τ : Config I.D) (p : Path I.J₀ ((PSig).input (Fin.castAdd _ ((PRo).coupon k))))
    (i : WordIdx (pdim PΦ PL) ((PSig).input (Fin.castAdd _ ((PRo).coupon k)))),
    LabelsFit PΦ PL _ p i →
    InSupp (posOp _ (inProj (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (cfgList τ)) (ptAt PΦ PL Pt (cfgList τ))
      (Fin.castAdd _ ((PRo).coupon k), refs₀))) i →
    StepsOK (roleCs I.lineR (tagSteps I.tagTr) (PRo).words k τ).1 (lab p)
  hout : ∀ k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀), isGuardedRole k = true →
    ∀ (τ : Config I.D) (q : Path I.J₀ ((PSig).output (Fin.castAdd _ ((PRo).coupon k))))
    (o : WordIdx (pdim PΦ PL) ((PSig).output (Fin.castAdd _ ((PRo).coupon k)))),
    LabelsFit PΦ PL _ q o →
    InSupp (posOp _ (outProj PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (cfgList τ)) (ptAt PΦ PL Pt (cfgList τ))
      (Fin.castAdd _ ((PRo).coupon k), refs₀))) o →
    StepsOK (roleCs I.lineR (tagSteps I.tagTr) (PRo).words k τ).2 (lab q)
  hio : ∀ k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀), isPlain k = true →
    ∀ (τ : Config I.D) (l c : I.J₀)
    (p : Path I.J₀ ((PSig).input (Fin.castAdd _ ((PRo).coupon k))))
    (q : Path I.J₀ ((PSig).output (Fin.castAdd _ ((PRo).coupon k))))
    (o : WordIdx (pdim PΦ PL) ((PSig).output (Fin.castAdd _ ((PRo).coupon k))))
    (i : WordIdx (pdim PΦ PL) ((PSig).input (Fin.castAdd _ ((PRo).coupon k)))),
    couponBlk PRo (physRoleOf T R) PΦ (physLetterT T R) Pt Pt (fun z => FamR z)
      ((PRo).coupon k) (cfgList τ) l c o i ≠ 0 →
    p 0 = l → p (Fin.last _) = c → q 0 = l → q (Fin.last _) = c →
    LabelsFit PΦ PL _ q o → LabelsFit PΦ PL _ p i →
    StepsOK (roleCsP I.lineR (tagSteps I.tagTr) (PRo).words k τ).1 (lab p) ∧
      StepsOK (roleCsP I.lineR (tagSteps I.tagTr) (PRo).words k τ).2 (lab q)
  hrd : ∀ (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀), IsSortT PRo x → c ≠ I.tagTr v • b →
    codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v) = 0

/-- **The entries at the cut** (the premises of `cutQ_hK`): the field range of the embedding is closed under `star`
and holds the entries of the components of the controlled projectors, of the unitors, of the coupon maps and of the
tensor maps along the suffixes of the words of the atoms. -/
structure CutQEntryLaws : Prop where
  hKs : ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, star z ∈ RingHom.fieldRange R.L.complexEmbedding
  hQl : ∀ x b c i, EntriesIn (RingHom.fieldRange R.L.complexEmbedding) (codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c i)
  hQc : ∀ x b c i, EntriesIn (RingHom.fieldRange R.L.complexEmbedding) (codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c i)
  hU : ∀ (x : Fin (physTables T R).letters) (b c : I.J₀),
    EntriesIn (RingHom.fieldRange R.L.complexEmbedding) ((PΦ).map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
      EntriesIn (RingHom.fieldRange R.L.complexEmbedding) ((PΦ).map ⟨_, mem_unitR' (.letter (PL x))⟩ b c)
  hG : ∀ c h b d, EntriesIn (RingHom.fieldRange R.L.complexEmbedding)
    ((PΦ).map ⟨gRZ T R I.toCutPalData.Z c h, (gRZ_rRealB I.toCutPalData T R c h).mem⟩ b d)
  hJ : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
    ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
    ∀ b c : I.J₀, EntriesIn (RingHom.fieldRange R.L.complexEmbedding) ((PΦ).J (ofList PL [x]) (ofList PL w) b c)
  hAp : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
    ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
    ∀ b c : I.J₀, EntriesIn (RingHom.fieldRange R.L.complexEmbedding)
      ((PΦ).map (appInv (F := BF) PL [x] w) b c)
  hJL : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
    ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
    ∀ b c : I.J₀, EntriesIn (RingHom.fieldRange R.L.complexEmbedding) ((PΦ).J (.letter (PL x)) (ofList PL w) b c)

open Classical in
/-- **The sectors carried at the cut** (the premises of `cutQ_hεC_abs` and `CutGaugeQ.blockSecs_of_laws`): the
components of the controlled projectors keep the families of the readers (`hkeepL`, `hkeepR`); the projectors of the
tags hold the coordinates of the tag on `A` (`hPtA`) and step the labels (`hshift`); the lines step the labels
(`hLD`); the generator carrying the sign on `A` is the right one (`hrSA`); and the port laws of the root and of the
collected blocks hold at the summed sectors at every tuple of tags (`hXTroot`, `hXTblk`). -/
structure CutQSecLaws : Prop where
  hkeepL : ∀ (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀), IsSortT PRo x →
    codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * RdF x v b c = RdF x v b c
  hkeepR : ∀ (x : Fin (physTables T R).letters) (v : Fin I.D) (b c : I.J₀), IsSortT PRo x →
    RdF x v b c * codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = RdF x v b c
  hPtA : ∀ v (p : I.J₀ × I.J₀) (c : I.Rg.Idx (.letter (cutL .even)) p.1 p.2),
    InSupp (Pt ((PRo).letter .even) v) (totEquiv PΦ PL ((PRo).letter .even) ⟨p, c⟩) → famA p.1 p.2 c = tg v
  hshift : ∀ x v s, IsSortT PRo x → InSupp (Pt x v) s →
    (coordLabels PΦ PL x s).2 = (tagSteps I.tagTr v : Equiv.Perm I.J₀) • (coordLabels PΦ PL x s).1
  hLD : LineDims PRo I.lineR PΦ PL
  hrSA : rS ((PRo).letter .even) = true
  hXTroot : ∀ (z : List (Fin I.D)) (refs : TagRefs) (b c : I.J₀),
    KHolds (hQ.qCoordsQ PRo PσL hlA2 hlX2 HS) (fun x t => (QSQ) x t + (QSA) x t) rS
      (fun j i => kronFam PΦ PL
        (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
        (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt z) (ptAt PΦ PL Pt z) (FamR z))
        (Fin.castAdd (physTables T R).letters ((PRo).coupon .root), refs) b c
        (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ j)
        (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ i))
      (.out false true 0 0 0)
  hXTblk : ∀ (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (z : List (Fin I.D)) (refs : TagRefs) (b c : I.J₀),
    ∀ r ∈ roleRels PRo (uC (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w))) (refConfig (z, z) refs)
      b c) (.block w),
    KHolds (hQ.qCoordsQ PRo PσL hlA2 hlX2 HS) (fun x t => (QSQ) x t + (QSA) x t) rS
      (fun j i => kronFam PΦ PL
        (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
        (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt z) (ptAt PΦ PL Pt z) (FamR z))
        (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w)), refs) b c
        (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ j)
        (embW (liveEmb (fullCoords PΦ PL) (hQ.LiveKG PRo PσL)) _ i)) r

set_option maxHeartbeats 400000 in
open Classical in
/-- **The bit split of type Q of the fibre family at the cut** (Lemmas 17.26 and 17.27):
`cutQSplitOfPhaseC` at the coordinates `cutQCoordsOf`, the sectors `qSecQ` of the typed `X` and `qSecA` of `A`, the
line parities `physLineOff` and the sector vectors `cutQεC`, from the port laws (`hPL`), the totals (`hPa`), the fibre
laws (`hFi`), the entries (`hEn`, `hIK`), the sectors carried (`hSe`), the vanishing off the live tuples (`hlive`) and
the reading of the tags by the edge bits (`huc`, `hup`). -/
def cutQSplitAt
    (hPL : CutQPortLaws (I := I) (R := R) (hQ := hQ) (hlA2 := hlA2) (hlX2 := hlX2) (C₀ := C₀) (O := O) (hO := hO)
      (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (hzero := hzero) (e := e) (qL := qL) (qR := qR)
      (Ggen := Ggen) (Γc := Γc) (rS := rS) (uEt := uEt))
    (hPa : CutQParLaws (I := I) (R := R) (hQ := hQ) (hlA2 := hlA2) (hlX2 := hlX2) (C₀ := C₀) (RQℓ := RQℓ)
      (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (e := e) (Γ := Γ) (Γc := Γc) (γ := γ) (gl := gl))
    (hFi : CutQFibLaws (I := I) (R := R) (hQ := hQ) (C₀ := C₀) (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq)
      (e := e) (Pt := Pt))
    (hEn : CutQEntryLaws (I := I) (R := R) (hQ := hQ) (C₀ := C₀) (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq))
    (hSe : CutQSecLaws (I := I) (R := R) (hQ := hQ) (hlA2 := hlA2) (hlX2 := hlX2) (C₀ := C₀) (RQℓ := RQℓ)
      (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (e := e) (tg := tg) (uC := uC) (Pt := Pt) (rS := rS))
    (hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) (a : RefAtom PSig)
      (b c : I.J₀) (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
      (¬ AllLive (fullCoords PΦ PL) (CC).live ((PSig).output a.1) j ∨
        ¬ AllLive (fullCoords PΦ PL) (CC).live ((PSig).input a.1) i) → (PFam G t) a b c j i = 0)
    (huc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) c (r r' : TagRefs),
      refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
        ∀ b d, uEt G t (c, r) b d = uEt G t (c, r') b d)
    (hup : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin I.D)
      (a : RefAtomL PSig (1 + 2 * Lf.period)),
      (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
        ∀ b d, uEt G z (forgetL a) b d = uEt G z' (forgetL a) b d)
    (hIK : Complex.I ∈ RingHom.fieldRange R.L.complexEmbedding) :
    CutQSplit T R BF I.Pp GG C₀ O hO RQℓ hRQℓ RQ h_rq (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R)
      hzero e I.tagTr I.lineR CC :=
  cutQSplitOfPhaseC T R BF I.Pp GG C₀ O hO RQℓ hRQℓ RQ h_rq (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) hzero e I.tagTr I.lineR CC (QSQ) rS
    (hQ.qCoordsQ_μ12 PRo PσL hlA2 hlX2 HS) (hQ.qCoordsQ_μ_even PRo PσL hlA2 hlX2 HS)
    (hQ.qCoordsQ_μ_odd PRo PσL hlA2 hlX2 HS) (hQ.qCoordsQ_μ_line PRo PσL hlA2 hlX2 HS)
    (fun x t hx => hQ.qSecQ_eq_zero PRo PσL hlA2 hlX2 HS x t hx) (fun _ => physLineOff T R I.lineR gl) uEt
    (fun G t a b c j i y h => cutQ_hpar (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := C₀) (O := O) (hO := hO)
      (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (hzero := hzero) (e := e) (lineR := I.lineR) (C := CC)
      (Ggen := Ggen) (Γ := Γ) (Γc := Γc) (γ := γ) (gl := gl) (sec := fun x t => (QSQ) x t + (QSA) x t) (rS := rS)
      hPa.hs hPa.hγ hPa.hgl0 hPa.hl hPa.hΓP hPa.hΨF hPL.hLG hPa.hzc G t a b c j i y h)
    hlive
    (fun G t a p q h0 hl hlaw => cutQ_hfib (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := C₀) (O := O) (hO := hO)
      (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (hzero := hzero) (e := e) (tagTr := I.tagTr)
      (lineR := I.lineR) (Pt := Pt) hFi.hPj hFi.hin hFi.hout hFi.hio hFi.hrd G t a p q h0 hl hlaw)
    (fun G t c r r' h => cutQ_hΨc (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := C₀) (O := O) (hO := hO)
      (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (hzero := hzero) (e := e) G t c r r' h)
    huc
    (fun G z z' a h => cutQ_hΨp (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := C₀) (O := O) (hO := hO)
      (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (hzero := hzero) (e := e) G z z' a h)
    hup hIK
    (fun G t a b c j i => cutQ_hK (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := C₀) (O := O) (hO := hO)
      (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (hzero := hzero) (e := e)
      hEn.hKs hEn.hQl hEn.hQc hEn.hU hEn.hG hEn.hJ hEn.hAp hEn.hJL G t a b c j i)
    (cutQεC I R (V := V) (famA := famA) tg uC) (fun _ j i => epsOfA (QSA) ((PRo).letter .even) j i) (QSA)
    (fun a j i => hsecA_epsOfA PRo (QSA) (fun x t hx => hQ.qSecA_eq_zero PRo PσL hlA2 hlX2 HS x t hx) a j i)
    (fun G t a b c => cutQ_hX (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := C₀) (O := O) (hO := hO)
      (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (hzero := hzero) (e := e) (C := CC) (qL := qL) (qR := qR)
      (Ggen := Ggen) (Γc := Γc) (sec := fun x t => (QSQ) x t + (QSA) x t) (rS := rS) (uEt := uEt)
      hPL.hcolG hPL.hroot hPL.hcounit hPL.hcopy hPL.hsplit hPL.hcup hPL.hcap hPL.hGl hPL.hcomm hPL.hLG hPL.hrdG
      hPL.htw G t a b c)
    (fun G t a b c j i h => cutQ_hεC_abs I R hQ hlA2 hlX2 C₀ O hO RQℓ hRQℓ RQ h_rq (gRZ T R I.toCutPalData.Z)
      (gRZ_rRealB I.toCutPalData T R) hzero e (RdF) (fun _ _ _ _ => rfl) hSe.hkeepL hSe.hkeepR Pt hFi.hPj tg hSe.hPtA
      hSe.hshift hSe.hLD rS hSe.hrSA hSe.hXTroot (cutQBlkSec I R (V := V) (famA := famA) tg uC)
      (hQ.blockSecs_of_laws PRo PσL hlA2 hlX2 I.tagTr tg Pt hSe.hPtA hSe.hshift (physRoleOf T R) (FamR) uC HS rS
        (physRoles_roleOf_coupon T R) hSe.hrSA hSe.hXTblk) G t a b c j i h)

end CutQSplitAt

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
