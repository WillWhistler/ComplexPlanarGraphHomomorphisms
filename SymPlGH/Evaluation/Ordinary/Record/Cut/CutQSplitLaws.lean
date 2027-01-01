module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitPhase
public import SymPlGH.Evaluation.Ordinary.Record.Q.QAtomKHolds
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysLaws
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysTagCongr
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The bit split of type Q of the fibre family at the cut palette from the laws of the atoms

Lemma 17.27, Clifford summands (the port laws of the roles and readers; the grading of the bits), Lemma 17.27 and
Theorem 17.1, Clifford summands.

On the cut palette, the bit split of type Q of the fibre family of the configured data (`cutQSplitOfPhase`) holds
from the laws of its atoms (`cutQSplitOfLaws`): the port laws on the live coordinates of every atom
(`kHolds_atoms_live`: the unit laws of the roles without twisted generator with the odd generators `qL`, `qR`, the
reader commutation, the port laws `htw` of the roles with a twisted generator), the totals of the bit blocks
(`physKron_bitSum`, with the parities of the lines `physLineOff`), the supports of the fibre blocks
(`physKron_fibreBlk_zero`), the reading of the tags through the references (`physKron_congr_refConfig`,
`physKron_congr_refPos`) and the entries in the range of the embedding (`physKron_mem`).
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

section CutQSplitLaws

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ}
  (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C₀ : CodeFibre Pp.fibre Dp) (O : CodeOps (cutPalB pd)) (hO : OpsLiteral C₀ O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB pd).dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := cutPalB pd) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat (cutPalB pd).dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := cutPalB pd) (RQ x))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := cutPalB pd) (0 : Mat (cutPalB pd).dim X Y))
  {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

open scoped Notation.PΦ Notation.PC SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo
  Notation.PSig_2 Notation.PEx

set_option hygiene false in
local notation "PFam" G:max t:max =>
  (physKFam T R (cutPalB pd) Pp gg (CodeFibre.gauge Pp gg C₀) O hO.gauge RQℓ hRQℓ RQℓ hRQℓ (gRZ T R pd.Z)
    (gRZ_rRealB pd T R) hzero RQ h_rq e G t)

set_option hygiene false in
local notation "PFL" G:max t:max =>
  (liveFam (fullCoords (PlainPalette.fibre (Pp.gauge gg)) (someL (physLetterT T R))) C.live
    (inp := fun a : RefAtom (withReaders (physTables T R).signature) =>
      (withReaders (physTables T R).signature).input a.1)
    (out := fun a => (withReaders (physTables T R).signature).output a.1)
    (physKFam T R (cutPalB pd) Pp gg (CodeFibre.gauge Pp gg C₀) O hO.gauge RQℓ hRQℓ RQℓ hRQℓ (gRZ T R pd.Z)
      (gRZ_rRealB pd T R) hzero RQ h_rq e G t))

open scoped Notation.RdF_2

variable {LB : LetterBends PRo (cutPalB pd) (physLetterT T R)}
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable (C : CutQCoords T R (cutPalB pd) Pp gg LB (D := D))
  (qL qR : LetterOps (Rg := Rg))
  (Ggen : Bool → ∀ x : Fin (physTables T R).letters, Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
  (Γ Γc γ : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
  (gl : Fin (physTables T R).letters → J₀ → ZMod 2)
  (sec : ∀ x, Fin (C.Cq.dim₀ x) → Fin 2) (rS : Fin (physTables T R).letters → Bool)
  (Pt : ∀ x : Fin (physTables T R).letters, Fin D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
  (uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin D) → RefAtom PSig → J₀ → J₀ →
    Fin 2 × Fin 2)

/-- **The port laws of the atoms on the live coordinates at the cut palette** (the hypothesis `hX` of
`cutQSplitOfPhase`; Section 17, Clifford summands): the letter operators `Ggen` of the generators read through the
letter columns are the odd generators `qL`, `qR` in the gauge (`hcolG`) and keep the labels (`hGl`), with the parity
of the carriers they commute with the reader projectors (`hcomm`) and restrict on the live coordinates to the odd
generators and the parity of the bits (`hLG`); the unit laws of the roles without twisted generator, the reader
commutation (`hrdG`) and the port laws `htw` of the roles with a twisted generator at the edge and line bits `uEt`. -/
theorem cutQ_hX
    (hcolG : ∀ Q x a b, colBlocks PΦ PL (Ggen Q) x a b =
      gg.U (.letter (PL x)) a b * cond Q qR qL (PL x) () 0 0 a b * (gg.U (.letter (PL x)) a b)ᴴ)
    (hroot : UnitLawRoot T Pp qL qR) (hcounit : UnitLawCounit T Pp qL qR)
    (hcopy : UnitLawCopy T Pp qL qR) (hsplit : UnitLawSplit T Pp qL qR) (hcup : UnitLawCup T Pp qL qR)
    (hcap : UnitLawCap T Pp qL qR)
    (hGl : ∀ Q x s s', Ggen Q x s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s')
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) Ggen
      (fun x => gradingOp (Γc x)) fun x => physPj T R (cutPalB pd) PΦ PC RQℓ hRQℓ e z x t')
    (hLG : LiveGens (fullCoords PΦ PL) Ggen (fun x => gradingOp (Γc x)) C.live C.Cq sec rS)
    (hrdG : ∀ (z : List (Fin D)) (x : Fin (physTables T R).letters) (r : TagRefs) (b d : J₀) (Q : Bool),
      GSHolds PΦ PL Ggen (fun x => gradingOp (Γc x))
        (physFam T R (cutPalB pd) (gRZ T R pd.Z) (gRZ_rRealB pd T R) PΦ RdF z (Fin.natAdd _ x, r) b d)
        (.comm Q Q 0 false 0 0))
    (htw : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (b d : J₀)
      (c : Fin (physTables T R).signature.coupons) (r : TagRefs), ¬ PlainBitRole (physRoleOf T R c) →
      ∀ rl ∈ roleRels PRo (uEt G t (Fin.castAdd _ c, r) b d) (physRoleOf T R c),
        KHolds C.Cq sec rS ((PFL G t) (Fin.castAdd _ c, r) b d) rl)
    (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig) (b d : J₀) :
    ∀ rl ∈ atomRels PRo (physRoleOf T R) (fun a' => uEt G t a' b d) a, KHolds C.Cq sec rS ((PFL G t) a b d) rl :=
  kHolds_atoms_live T R Pp gg hzero PC O hO.gauge RQℓ hRQℓ RQ h_rq e qL qR Ggen
    (fun x => gradingOp (Γc x)) hcolG hroot hcounit hcopy hsplit hcup hcap hGl
    (fun x s s' h => labelDiag_gradFam Γc 0 x s s' h) hcomm hLG hrdG (fun a' => uEt G t a' b d) t b d
    (htw G t b d) a

set_option maxHeartbeats 240000 in
/-- **The totals of the bit blocks at the cut palette** (the hypothesis `hpar` of `cutQSplitOfPhase`, with the parities
of the lines `physLineOff`; Section 17, Clifford summands). -/
theorem cutQ_hpar (hs : ∀ x t, Γ x t = Γc x t + γ x t) (hγ : ∀ x t, γ x t = gl x (coordLabels PΦ PL x t).1)
    (hgl0 : ∀ x, physLst T R lineR x = none → gl x = fun _ => 0)
    (hl : ∀ x t (π : Equiv.Perm J₀), physLst T R lineR x = some π →
      (coordLabels PΦ PL x t).2 = π (coordLabels PΦ PL x t).1)
    (hΓP : ∀ {kt : ℕ} (z : Fin kt → Fin D) x t, gradingOp (Γ x) * physPj T R (cutPalB pd) PΦ PC RQℓ hRQℓ e z x t =
      physPj T R (cutPalB pd) PΦ PC RQℓ hRQℓ e z x t * gradingOp (Γ x))
    (hΨF : ∀ (z : List (Fin D)) (a : RefAtom PSig) (b d : J₀),
      (kronAt PΦ PL ((PSig).output a.1) b d)ᴴ * posOp ((PSig).output a.1) (gradFam Γ) *
          kronAt PΦ PL ((PSig).output a.1) b d *
          physFam T R (cutPalB pd) (gRZ T R pd.Z) (gRZ_rRealB pd T R) PΦ RdF z a b d =
        physFam T R (cutPalB pd) (gRZ T R pd.Z) (gRZ_rRealB pd T R) PΦ RdF z a b d *
          ((kronAt PΦ PL ((PSig).input a.1) b d)ᴴ * posOp ((PSig).input a.1) (gradFam Γ) *
            kronAt PΦ PL ((PSig).input a.1) b d))
    (hLG : LiveGens (fullCoords PΦ PL) Ggen (fun x => gradingOp (Γc x)) C.live C.Cq sec rS)
    (hzc : ∀ x t s, gradingOp (Γc x) (liveEmb (fullCoords PΦ PL) C.live x t) s ≠ 0 →
      ∃ t', liveEmb (fullCoords PΦ PL) C.live x t' = s)
    (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig) (b d : J₀)
    (j : WordIdx C.Cq.dim₀ ((PSig).output a.1)) (i : WordIdx C.Cq.dim₀ ((PSig).input a.1))
    (y : WordIdx C.Cq.μx ((PSig).output a.1) × WordIdx C.Cq.μx ((PSig).input a.1))
    (h : bitBlk C.Cq.sp ((PFL G t) a b d) j i y.1 y.2 ≠ 0) :
    bitSum ((PSig).output a.1) ((PSig).input a.1) y = physLineOff T R lineR gl a.1 b d :=
  physKron_bitSum T R (cutPalB pd) PΦ PC O RQℓ hRQℓ RQ h_rq (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero hO.gauge e
    lineR Γ Γc γ gl Ggen hs hγ hgl0 hl hΓP hΨF hLG hzc t a b d j i y h

set_option maxHeartbeats 260000 in
/-- **The fibre blocks vanish off the law at the cut palette** (the hypothesis `hfib` of
`cutQSplitOfPhase`; Lemma 17.27): the reader projectors are the projectors `Pt` of the tags (`hPj`),
which step the labels as the laws prescribe
(`hin`, `hout`, `hio`), and the components of the readers of the sort letters vanish off the steps of their tags
(`hrd`). -/
theorem cutQ_hfib
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin D), physPj T R (cutPalB pd) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hin : ∀ k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀), isGuardedRole k = true →
      ∀ (τ : Config D) (p : Path J₀ ((PSig).input (Fin.castAdd _ ((PRo).coupon k))))
      (i : WordIdx (pdim PΦ PL) ((PSig).input (Fin.castAdd _ ((PRo).coupon k)))),
      LabelsFit PΦ PL _ p i →
      InSupp (posOp _ (inProj (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (cfgList τ)) (ptAt PΦ PL Pt (cfgList τ))
        (Fin.castAdd _ ((PRo).coupon k), refs₀))) i →
      StepsOK (roleCs lineR (tagSteps tagTr) (PRo).words k τ).1 (lab p))
    (hout : ∀ k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀), isGuardedRole k = true →
      ∀ (τ : Config D) (q : Path J₀ ((PSig).output (Fin.castAdd _ ((PRo).coupon k))))
      (o : WordIdx (pdim PΦ PL) ((PSig).output (Fin.castAdd _ ((PRo).coupon k)))),
      LabelsFit PΦ PL _ q o →
      InSupp (posOp _ (outProj PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (cfgList τ)) (ptAt PΦ PL Pt (cfgList τ))
        (Fin.castAdd _ ((PRo).coupon k), refs₀))) o →
      StepsOK (roleCs lineR (tagSteps tagTr) (PRo).words k τ).2 (lab q))
    (hio : ∀ k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀), isPlain k = true →
      ∀ (τ : Config D) (l c : J₀)
      (p : Path J₀ ((PSig).input (Fin.castAdd _ ((PRo).coupon k))))
      (q : Path J₀ ((PSig).output (Fin.castAdd _ ((PRo).coupon k))))
      (o : WordIdx (pdim PΦ PL) ((PSig).output (Fin.castAdd _ ((PRo).coupon k))))
      (i : WordIdx (pdim PΦ PL) ((PSig).input (Fin.castAdd _ ((PRo).coupon k)))),
      couponBlk PRo (physRoleOf T R) PΦ (physLetterT T R) Pt Pt
          (fun z => physFam T R (cutPalB pd) (gRZ T R pd.Z) (gRZ_rRealB pd T R) PΦ RdF z)
        ((PRo).coupon k) (cfgList τ) l c o i ≠ 0 →
      p 0 = l → p (Fin.last _) = c → q 0 = l → q (Fin.last _) = c →
      LabelsFit PΦ PL _ q o → LabelsFit PΦ PL _ p i →
      StepsOK (roleCsP lineR (tagSteps tagTr) (PRo).words k τ).1 (lab p) ∧
        StepsOK (roleCsP lineR (tagSteps tagTr) (PRo).words k τ).2 (lab q))
    (hrd : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x → c ≠ tagTr v • b →
      codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c (e v) = 0)
    (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (p : Path J₀ ((PSig).input a.1)) (q : Path J₀ ((PSig).output a.1)) (h0 : q 0 = p 0)
    (hl : q (Fin.last _) = p (Fin.last _))
    (hlaw : fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p ≠ some q) :
    fibreBlkK (fullCoords PΦ PL) (PFam G t) a p q = 0 :=
  physKron_fibreBlk_zero T R (cutPalB pd) PΦ PC O RQℓ hRQℓ RQ h_rq (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero hO.gauge e
    tagTr lineR Pt hPj hin hout hio hrd t a p q h0 hl hlaw

set_option maxHeartbeats 230000 in
/-- **The family reads the tags through the configuration of the references at the cut palette** (the hypothesis
`hΨc` of `cutQSplitOfPhase`). -/
theorem cutQ_hΨc (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (c : Fin (PSig).coupons)
    (r r' : TagRefs) (h : refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r') :
    (PFam G t) (c, r) = (PFam G t) (c, r') :=
  physKron_congr_refConfig T R (cutPalB pd) PΦ PC O RQℓ hRQℓ RQ h_rq (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero
    hO.gauge e t c r r' h

set_option maxHeartbeats 230000 in
/-- **The family depends only on the tags at the positions of the references at the cut palette** (the hypothesis
`hΨp` of `cutQSplitOfPhase`). -/
theorem cutQ_hΨp (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)) (h : ∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) :
    (PFam G z) (forgetL a) = (PFam G z') (forgetL a) :=
  physKron_congr_refPos T R (cutPalB pd) PΦ PC O RQℓ hRQℓ RQ h_rq (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero hO.gauge
    e z z' a h

/-- **The entries of the family lie in the range of the embedding at the cut palette** (the hypothesis `hK` of
`cutQSplitOfPhase`; Lemma 17.26), when those of the components of the controlled projectors, the unitors, the coupon
maps and the tensor maps along the words of the atoms of the gauged fibre do. -/
theorem cutQ_hK
    (hKs : ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, star z ∈ RingHom.fieldRange R.L.complexEmbedding)
    (hQl : ∀ x b c i, EntriesIn (RingHom.fieldRange R.L.complexEmbedding) (codeCompOf PC ⟨RQℓ x, (hRQℓ x).mem⟩ b c i))
    (hQ : ∀ x b c i, EntriesIn (RingHom.fieldRange R.L.complexEmbedding) (codeCompOf PC ⟨RQ x, (h_rq x).mem⟩ b c i))
    (hU : ∀ (x : Fin (physTables T R).letters) (b c : J₀),
      EntriesIn (RingHom.fieldRange R.L.complexEmbedding) ((PΦ).map ⟨_, mem_unitR_symm (.letter (PL x))⟩ b c) ∧
        EntriesIn (RingHom.fieldRange R.L.complexEmbedding) ((PΦ).map ⟨_, mem_unitR' (.letter (PL x))⟩ b c))
    (hG : ∀ c h b d, EntriesIn (RingHom.fieldRange R.L.complexEmbedding)
      ((PΦ).map ⟨gRZ T R pd.Z c h, (gRZ_rRealB pd T R c h).mem⟩ b d))
    (hJ : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn (RingHom.fieldRange R.L.complexEmbedding) ((PΦ).J (ofList PL [x]) (ofList PL w) b c))
    (hAp : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn (RingHom.fieldRange R.L.complexEmbedding)
        ((PΦ).map (appInv (F := cutPalB pd) PL [x] w) b c))
    (hJL : ∀ (a : RefAtom PSig) (x : Fin (physTables T R).letters) (w : List (Fin (physTables T R).letters)),
      ((x :: w) <:+ (PSig).input a.1 ∨ (x :: w) <:+ (PSig).output a.1) →
      ∀ b c : J₀, EntriesIn (RingHom.fieldRange R.L.complexEmbedding) ((PΦ).J (.letter (PL x)) (ofList PL w) b c))
    (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig) (b c : J₀)
    (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)) :
    (PFam G t) a b c j i ∈ R.L.complexEmbedding.range :=
  RingHom.mem_range.mpr (RingHom.mem_fieldRange.mp
    (physKron_mem T R (cutPalB pd) PΦ PC O RQℓ hRQℓ RQ h_rq (gRZ T R pd.Z) (gRZ_rRealB pd T R) hzero hO.gauge e
      hKs hQl hQ hU hG hJ hAp hJL t a b c j i))

end CutQSplitLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
