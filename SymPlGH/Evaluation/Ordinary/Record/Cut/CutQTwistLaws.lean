module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQRootLaws
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysBitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitTwistProj
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitTwistShape
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitTwistShape
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitTwistShape
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPhysGenProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The port laws of the roles with a twisted generator at the type-Q cut

See Lemma 17.27.

The fibre family of the atoms at a tuple of tags is the configured family of the projectors of the tags
(`cutQ_kron_cfg`), in Kronecker coordinates the Kronecker form of the fibre family between the projectors of the
output and the input readers (`kronFam_projFamily`). A bit law of a role with a twisted generator at one port gives a
port law of the Kronecker form with the twisted generator (`gsHolds_coupon_comm`, `gHolds_of_gsHolds`); when on the
range of the projector of that port the untwisted generator is the twisted one times a scalar, the configured family
satisfies the port law with the untwisted generator and that scalar (`gHolds_twist_out`, `gHolds_twist_in`), and so on
the live coordinates (`cutQ_kHolds_twOut`, `cutQ_kHolds_twIn`).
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

section TwistLaws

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

variable {rA : ∀ l m : I.J₀, Matrix (I.Rg.Idx (.letter (cutL .even)) l m) (I.Rg.Idx (.letter (cutL .even)) l m) ℂ}
  (hR : CutGaugeQR (physRoles T R) I.Pp (physLetterT T R) (cutLB T R) I.mL I.mR (I.Tf (cutL .even))
    (I.ιA (cutL .even)) I.blkOf (fun b l m => I.readProjL R (.odd b) l m) V famA multA rowA colA blkX rowX colX
    multX liveX πX lA GrA lX rX GrX (qMultStd K₀) rA)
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

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.HQ_2
  Notation.GG_2 Notation.PΦ_4 Notation.PC_PKs_etc Notation.PSig_2 Notation.HS Notation.GGn_PKF_etc

open Classical in
/-- The grading of the carriers keeps the labels. -/
theorem cutQ_gradLabels (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2) :
    ∀ x s s', gradingOp (Γc x) s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s' := by
  intro x s s' h
  by_cases hs : s = s'
  · rw [hs]
  · exact absurd (diagonal_apply_ne _ hs) h

/-- The projectors of the tags keep the labels when they are the reader projectors. -/
theorem cutQ_ptLabels
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    {kt : ℕ} (t : Fin kt → Fin I.D) :
    ∀ x t' s s', ptAt PΦ PL Pt (List.ofFn t) x t' s s' ≠ 0 → coordLabels PΦ PL x s = coordLabels PΦ PL x s' :=
  fun x t' s s' h => physPj_labels T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e t x t' s s' (by rw [hPj]; exact h)

include hO hzero in
/-- **A port law of the Kronecker form of a coupon atom between the projectors of its readers is a port law of the
fibre family of the atoms on the live coordinates** at every tuple of tags (`cutQ_kron_cfg`, `kronFam_projFamily`,
`kHolds_live_of_gHolds`). -/
theorem cutQ_kHolds_cfg (qL qR : LetterOps (Rg := I.Rg))
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    {live : ∀ x, Fin (pdim PΦ PL x) → Prop} [∀ x, DecidablePred (live x)]
    {Cq : QCoordsK (liveCoords (fullCoords PΦ PL) live)} {sec : ∀ x, Fin (Cq.dim₀ x) → Fin 2}
    {rS : Fin (physTables T R).letters → Bool}
    (hLG : LiveGens (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x)) live Cq sec rS)
    {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (r : TagRefs) (rl : QRel)
    (h : GHolds (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x))
      (posOp WO ((OPj t) ATk) *
        (KO * (FAMk * (KI)ᴴ)) * posOp WI ((IPj t) ATk)) rl) :
    KHolds Cq sec rS (liveFam (fullCoords PΦ PL) live (inp := fun a : RefAtom PSig => (PSig).input a.1)
      (out := fun a => (PSig).output a.1) (PKF t) ATk b d) rl := by
  have hPl := cutQ_ptLabels I R hR C₀ RQℓ hRQℓ e Pt hPj t
  rw [cutQ_kron_cfg I R hR C₀ O hO RQℓ hRQℓ RQ h_rq hzero e Pt hPj t, liveFam_eq_submatrix]
  have e4 : kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1)
      (out := fun a : RefAtom PSig => (PSig).output a.1)
      (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (List.ofFn t)) (ptAt PΦ PL Pt (List.ofFn t))
        (FamR (List.ofFn t))) ATk b d =
      posOp WO ((OPj t) ATk) *
        (KO * (FAMk * (KI)ᴴ)) * posOp WI ((IPj t) ATk) := by
    rw [show cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (List.ofFn t)) (ptAt PΦ PL Pt (List.ofFn t))
        (FamR (List.ofFn t)) = projFamily PΦ PL (OPj t) (IPj t) (FamR (List.ofFn t)) from rfl,
      kronFam_projFamily _ _ (labelDiag_outProj PRo (physRoleOf T R) PΦ PL _ _ hPl hPl)
        (labelDiag_inProj (physRoleOf T R) PΦ PL _ _ hPl hPl)]
    simp only [kronFam, Matrix.mul_assoc]
  rw [e4]
  exact kHolds_live_of_gHolds hLG _ _ h

/-- The input projectors of an atom commute with the generators and the grading. -/
theorem cutQ_gGenComm_in (qL qR : LetterOps (Rg := I.Rg))
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) GGn
      (fun x => gradingOp (Γc x)) fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z x t')
    {kt : ℕ} (t : Fin kt → Fin I.D) (a : RefAtom PSig) :
    GGenComm (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x)) ((IPj t) a) := by
  have hP : ∀ t', GLetterComm (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x))
      fun x => ptAt PΦ PL Pt (List.ofFn t) x t' := fun t' => by
    have h := hcomm t t'
    rwa [hPj] at h
  exact gGenComm_inProj (physRoleOf T R) PΦ PL GGn (fun x => gradingOp (Γc x)) _ _ hP hP a

/-- The output projectors of an atom commute with the generators and the grading. -/
theorem cutQ_gGenComm_out (qL qR : LetterOps (Rg := I.Rg))
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) GGn
      (fun x => gradingOp (Γc x)) fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z x t')
    {kt : ℕ} (t : Fin kt → Fin I.D) (a : RefAtom PSig) :
    GGenComm (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x)) ((OPj t) a) := by
  have hP : ∀ t', GLetterComm (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x))
      fun x => ptAt PΦ PL Pt (List.ofFn t) x t' := fun t' => by
    have h := hcomm t t'
    rwa [hPj] at h
  exact gGenComm_outProj PRo (physRoleOf T R) PΦ PL GGn (fun x => gradingOp (Γc x)) _ _ hP hP a

include hzero in
/-- **A bit law with a twisted generator `Ht` at the output gives the port law of the Kronecker form between the
projectors of the readers** with the untwisted generator and the scalar `iPow e'` of the twist on the range of the
output projector (`hFo`). -/
theorem cutQ_gHolds_twOut (qL qR : LetterOps (Rg := I.Rg))
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) GGn
      (fun x => gradingOp (Γc x)) fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z x t')
    {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (r : TagRefs)
    (Ht : LetterOps (Rg := I.Rg)) (P Q : Bool) (e' : Fin 4) (m m' : ℕ)
    (hlaw : ∀ h : RoleParity (physRoleOf T R ((PRo).coupon k)),
      shapeAt I.Pp.fibre PL (fun x a b => Ht (PL x) () 0 0 a b)
          ((physTables T R).signature.output ((PRo).coupon k)) m b d *
          I.Pp.fibre.map ⟨gRZ T R I.toCutPalData.Z _ h, (gRZ_rRealB I.toCutPalData T R _ h).mem⟩ b d =
        I.Pp.fibre.map ⟨gRZ T R I.toCutPalData.Z _ h, (gRZ_rRealB I.toCutPalData T R _ h).mem⟩ b d *
          shapeAt I.Pp.fibre PL (fun x a b => cond Q qR qL (PL x) () 0 0 a b)
            ((physTables T R).signature.input ((PRo).coupon k)) m' b d)
    (hFo : posOp WO (PosFam.single m (GGn P)) * posOp WO ((OPj t) ATk) * KO =
      iPow e' • (posOp WO ((OPj t) ATk) *
        posOp WO (PosFam.single m GTw) *
        KO)) :
    GHolds (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x)) (posOp WO ((OPj t) ATk) *
        (KO * (FAMk * (KI)ᴴ)) * posOp WI ((IPj t) ATk)) (.comm P Q e' false m m') := by
  have hG := gsHolds_coupon_comm T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) hzero RdF
    ((HQ).gaugeGens PRo PσL (fun P y l m => cond P (Ht y () 0 0 l m) (cond Q qR qL y () 0 0 l m)))
    (fun x => gradingOp (Γc x)) (fun P x a b => cond P (Ht (PL x) () 0 0 a b) (cond Q qR qL (PL x) () 0 0 a b))
    (fun P x a b => (HQ).colBlocks_gaugeGens PRo PσL _ P x a b) k true false m m' (List.ofFn t) r b d
    (fun h => hlaw h)
  have h2 := gHolds_of_gsHolds (fun P x s s' h => (HQ).gaugeGens_labels PRo PσL _ P x s s' h)
    (cutQ_gradLabels I R hR Γc) _ _ hG
  have hFi := cutQ_gGenComm_in I R hR C₀ RQℓ hRQℓ e qL qR Γc Pt hPj hcomm t ATk
  have hY : posOp WO (PosFam.single m GTw) *
        (KO * (FAMk * (KI)ᴴ)) =
      iPow 0 • (KO * (FAMk * (KI)ᴴ) *
        posOp WI (PosFam.single m' (GGn Q)) *
        (if false = true then posOp WI (PosFam.single m' (fun x => gradingOp (Γc x))) else 1)) := by
    have h2' := h2
    simp only [GHolds] at h2'
    rw [← Matrix.mul_assoc (KO)]
    exact h2'
  have h3 := gHolds_twist_out (K := fullCoords PΦ PL) (G := GGn) (Z := fun x => gradingOp (Γc x))
    (KO) (FAMk * (KI)ᴴ) ((OPj t) ATk) ((IPj t) ATk)
    GTw P Q 0 e' false m m' hY hFo hFi
  rw [add_zero] at h3
  exact h3

/-- **An untwisted generator passes the output projectors** (the twist relation with the scalar one). -/
theorem cutQ_twOut_plain (qL qR : LetterOps (Rg := I.Rg))
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) GGn
      (fun x => gradingOp (Γc x)) fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z x t')
    {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (r : TagRefs) (P : Bool) (m : ℕ) :
    posOp WO (PosFam.single m (GGn P)) * posOp WO ((OPj t) ATk) * KO =
      iPow 0 • (posOp WO ((OPj t) ATk) *
        posOp WO (PosFam.single m ((HQ).gaugeGens PRo PσL
          (fun _ y l m => cond P qR qL y () 0 0 l m) false)) * KO) := by
  rw [iPow_zero, one_smul]
  have h := posOp_single_gComm (cutQ_gGenComm_out I R hR C₀ RQℓ hRQℓ e qL qR Γc Pt hPj hcomm t ATk)
    WO m P
  rw [h]
  rfl

include hzero in
/-- **A bit law with a twisted generator `Ht` at the input gives the port law of the Kronecker form between the
projectors of the readers** (`.inn`) with the untwisted generator and the scalar `iPow e'` of the twist on the range
of the input projector (`hFi'`). -/
theorem cutQ_gHolds_twIn (qL qR : LetterOps (Rg := I.Rg))
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) GGn
      (fun x => gradingOp (Γc x)) fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z x t')
    {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (r : TagRefs)
    (Ht : LetterOps (Rg := I.Rg)) (P Q : Bool) (e' : Fin 4) (m m' : ℕ)
    (hlaw : ∀ h : RoleParity (physRoleOf T R ((PRo).coupon k)),
      I.Pp.fibre.map ⟨gRZ T R I.toCutPalData.Z _ h, (gRZ_rRealB I.toCutPalData T R _ h).mem⟩ b d *
          shapeAt I.Pp.fibre PL (fun x a b => cond P qR qL (PL x) () 0 0 a b)
            ((physTables T R).signature.input ((PRo).coupon k)) m b d =
        I.Pp.fibre.map ⟨gRZ T R I.toCutPalData.Z _ h, (gRZ_rRealB I.toCutPalData T R _ h).mem⟩ b d *
          shapeAt I.Pp.fibre PL (fun x a b => Ht (PL x) () 0 0 a b)
            ((physTables T R).signature.input ((PRo).coupon k)) m' b d)
    (hFi' : (KI)ᴴ * posOp WI (PosFam.single m' GTw) * posOp WI ((IPj t) ATk) =
      iPow e' • ((KI)ᴴ * posOp WI ((IPj t) ATk) * posOp WI (PosFam.single m' (GGn Q)))) :
    GHolds (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x)) (posOp WO ((OPj t) ATk) *
        (KO * (FAMk * (KI)ᴴ)) * posOp WI ((IPj t) ATk)) (.inn P Q e' m m') := by
  have hG := gsHolds_coupon_inn T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) hzero RdF
    ((HQ).gaugeGens PRo PσL (fun B y l m => cond B (Ht y () 0 0 l m) (cond P qR qL y () 0 0 l m)))
    (fun x => gradingOp (Γc x)) (fun B x a b => cond B (Ht (PL x) () 0 0 a b) (cond P qR qL (PL x) () 0 0 a b))
    (fun B x a b => (HQ).colBlocks_gaugeGens PRo PσL _ B x a b) k false true m m' (List.ofFn t) r b d
    (fun h => hlaw h)
  have h2 := gHolds_of_gsHolds (fun B x s s' h => (HQ).gaugeGens_labels PRo PσL _ B x s s' h)
    (cutQ_gradLabels I R hR Γc) _ _ hG
  have hFi := cutQ_gGenComm_in I R hR C₀ RQℓ hRQℓ e qL qR Γc Pt hPj hcomm t ATk
  have hY : KO * FAMk * (KI)ᴴ * posOp WI (PosFam.single m (GGn P)) =
      iPow 0 • (KO * FAMk * (KI)ᴴ * posOp WI (PosFam.single m' GTw)) := h2
  have h3 := gHolds_twist_in (K := fullCoords PΦ PL) (G := GGn) (Z := fun x => gradingOp (Γc x))
    (KO * FAMk) (KI) ((OPj t) ATk) ((IPj t) ATk)
    GTw P Q 0 e' m m' hY hFi' hFi
  rw [add_zero] at h3
  simpa only [Matrix.mul_assoc] using h3

set_option maxHeartbeats 300000 in
include hzero in
/-- **A bit law with a twisted generator `Ht` at the output against an untwisted one after the grading `qG` of the
input gives the port law of the Kronecker form between the projectors of the readers** with the parity at the input
(the edge, Lemma 17.20), the grading of the carriers being `qG` in the gauge (`hZG`). -/
theorem cutQ_gHolds_twOutZ (qL qR : LetterOps (Rg := I.Rg))
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) GGn
      (fun x => gradingOp (Γc x)) fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z x t')
    (qG : LetterOps (Rg := I.Rg))
    (hZG : ∀ x, gradingOp (Γc x) = (HQ).gaugePar PRo PσL (fun y l m => qG y () 0 0 l m) x)
    {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (r : TagRefs)
    (Ht : LetterOps (Rg := I.Rg)) (P Q : Bool) (e' : Fin 4) (m m' : ℕ)
    (hlaw : ∀ h : RoleParity (physRoleOf T R ((PRo).coupon k)),
      shapeAt I.Pp.fibre PL (fun x a b => Ht (PL x) () 0 0 a b)
          ((physTables T R).signature.output ((PRo).coupon k)) m b d *
          I.Pp.fibre.map ⟨gRZ T R I.toCutPalData.Z _ h, (gRZ_rRealB I.toCutPalData T R _ h).mem⟩ b d =
        I.Pp.fibre.map ⟨gRZ T R I.toCutPalData.Z _ h, (gRZ_rRealB I.toCutPalData T R _ h).mem⟩ b d *
          shapeAt I.Pp.fibre PL (fun x a b => cond Q qR qL (PL x) () 0 0 a b * qG (PL x) () 0 0 a b)
            ((physTables T R).signature.input ((PRo).coupon k)) m' b d)
    (hFo : posOp WO (PosFam.single m (GGn P)) * posOp WO ((OPj t) ATk) * KO =
      iPow e' • (posOp WO ((OPj t) ATk) *
        posOp WO (PosFam.single m GTw) *
        KO)) :
    GHolds (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x)) (posOp WO ((OPj t) ATk) *
        (KO * (FAMk * (KI)ᴴ)) * posOp WI ((IPj t) ATk)) (.comm P Q e' true m m') := by
  have hG := gsHolds_coupon_comm T R (cutPalB I.toCutPalData) I.Pp GG (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) hzero RdF
    ((HQ).gaugeGens PRo PσL (fun B y l m => cond B (Ht y () 0 0 l m) (cond Q qR qL y () 0 0 l m * qG y () 0 0 l m)))
    (fun x => gradingOp (Γc x))
    (fun B x a b => cond B (Ht (PL x) () 0 0 a b) (cond Q qR qL (PL x) () 0 0 a b * qG (PL x) () 0 0 a b))
    (fun B x a b => (HQ).colBlocks_gaugeGens PRo PσL _ B x a b) k true false m m' (List.ofFn t) r b d
    (fun h => hlaw h)
  have h2 := gHolds_of_gsHolds (fun B x s s' h => (HQ).gaugeGens_labels PRo PσL _ B x s s' h)
    (cutQ_gradLabels I R hR Γc) _ _ hG
  have hFi := cutQ_gGenComm_in I R hR C₀ RQℓ hRQℓ e qL qR Γc Pt hPj hcomm t ATk
  have hM : (HQ).gaugeGens PRo PσL
      (fun B y l m => cond B (Ht y () 0 0 l m) (cond Q qR qL y () 0 0 l m * qG y () 0 0 l m)) false =
      fun x => GGn Q x * gradingOp (Γc x) := by
    funext x
    rw [hZG]
    simp only [CutGaugeQ.gaugeGens, CutGaugeQ.gaugePar]
    rw [letterBlocksOp_mul]
    congr 1
    funext y a c
    have hU := ((HQ).unitary (PL y) a c).1
    simp only [Bool.cond_false, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((V (PL y) a c)ᴴ), hU, Matrix.one_mul]
  have hY : posOp WO (PosFam.single m GTw) *
        (KO * (FAMk * (KI)ᴴ)) =
      iPow 0 • (KO * (FAMk * (KI)ᴴ) *
        posOp WI (PosFam.single m' (GGn Q)) *
        (if true = true then posOp WI (PosFam.single m' (fun x => gradingOp (Γc x))) else 1)) := by
    have h2' : posOp WO (PosFam.single m GTw) * (KO * FAMk * (KI)ᴴ) =
        iPow 0 • (KO * FAMk * (KI)ᴴ * posOp WI (PosFam.single m' ((HQ).gaugeGens PRo PσL
          (fun B y l m => cond B (Ht y () 0 0 l m) (cond Q qR qL y () 0 0 l m * qG y () 0 0 l m)) false)) *
          (1 : Matrix (WordIdx (pdim PΦ PL) WI) (WordIdx (pdim PΦ PL) WI) ℂ)) := h2
    rw [hM, posOp_single_mul, Matrix.mul_one] at h2'
    rw [← Matrix.mul_assoc (KO), h2']
    simp only [Matrix.mul_assoc]
    rfl
  have h3 := gHolds_twist_out (K := fullCoords PΦ PL) (G := GGn) (Z := fun x => gradingOp (Γc x))
    (KO) (FAMk * (KI)ᴴ) ((OPj t) ATk) ((IPj t) ATk)
    GTw P Q 0 e' true m m' hY hFo hFi
  rw [add_zero] at h3
  exact h3

/-- **The twist relation at an output port**: on the range of the projectors of the output readers after the
Kronecker block, the untwisted generator `P` at position `m` is the twisted one `Ht` in the gauge times `iPow e'`. -/
def CutQTwOut (qL qR : LetterOps (Rg := I.Rg))
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (P : Bool) (m : ℕ)
    (Ht : LetterOps (Rg := I.Rg)) (e' : Fin 4) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀) : Prop :=
  posOp WO (PosFam.single m (GGn P)) * posOp WO ((OPj t) ATk) * KO =
    iPow e' • (posOp WO ((OPj t) ATk) * posOp WO (PosFam.single m GTw) * KO)

/-- **The twist relation at an input port**: on the range of the projectors of the input readers before the
Kronecker block, the twisted generator `Ht` in the gauge at position `m` is the untwisted one `P` times `iPow e'`. -/
def CutQTwIn (qL qR : LetterOps (Rg := I.Rg))
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (P : Bool) (m : ℕ)
    (Ht : LetterOps (Rg := I.Rg)) (e' : Fin 4) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀) : Prop :=
  (KI)ᴴ * posOp WI (PosFam.single m GTw) * posOp WI ((IPj t) ATk) =
    iPow e' • ((KI)ᴴ * posOp WI ((IPj t) ATk) * posOp WI (PosFam.single m (GGn P)))

set_option hygiene false in
local notation "UCk" k:max => (uC (Fin.castAdd _ ((PRo).coupon k)) (refConfig (List.ofFn t, List.ofFn t) r) b d)

set_option hygiene false in
local notation "TWO" k:max P:max m:max Ht:max ee:max =>
  (CutQTwOut I R hR qL qR Pt k P m Ht ee t r b d)

set_option hygiene false in
local notation "TWI" k:max P:max m:max Ht:max ee:max =>
  (CutQTwIn I R hR qL qR Pt k P m Ht ee t r b d)

set_option linter.unusedVariables false in
include hO hzero in
/-- **The port laws of the roles with a twisted generator at every tuple of tags** (the hypothesis `htwG` of
`cutQ_hXTblk`, Section 17): from the bit laws of the roles passing lines and of the edge with the twisted
generators `qLs`, `qRs`, `qLB`, `qLE`, `qRE` and the grading `qG` (the parity of the carriers in the gauge, `hZG`),
and at every port with a twisted generator the twist relation with the scalar of its bit in `uC`. -/
theorem cutQ_htwG (qL qR : LetterOps (Rg := I.Rg))
    (Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL) GGn
      (fun x => gradingOp (Γc x)) fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z x t')
    {live : ∀ x, Fin (pdim PΦ PL x) → Prop} [∀ x, DecidablePred (live x)]
    {Cq : QCoordsK (liveCoords (fullCoords PΦ PL) live)} {sec : ∀ x, Fin (Cq.dim₀ x) → Fin 2}
    {rS : Fin (physTables T R).letters → Bool}
    (hLG : LiveGens (fullCoords PΦ PL) GGn (fun x => gradingOp (Γc x)) live Cq sec rS)
    (qLs qRs : LineLetter Lf.period → LetterOps (Rg := I.Rg))
    (qLB : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀ → LetterOps (Rg := I.Rg))
    (qLE qRE : Bool → LetterOps (Rg := I.Rg)) (qG : LetterOps (Rg := I.Rg))
    (hEF : BitLawEvenField T I.Pp qL qR qLs) (hOF : BitLawOddField T I.Pp qL qR qLs)
    (hOL : BitLawOddLeaf T I.Pp qL qRs) (hEX : BitLawExch T I.Pp qL qR qLs qRs)
    (hBK : BitLawBlock T I.Pp qL qR qLB) (hED : BitLawEdge T I.Pp qL qR qLE qRE qG)
    (hZG : ∀ x, gradingOp (Γc x) = (HQ).gaugePar PRo PσL (fun y l m => qG y () 0 0 l m) x)
    (uC : Fin (PSig).coupons → Config I.D → I.J₀ → I.J₀ → Fin 2 × Fin 2)
    (twEF : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀) (r' : Fin Lf.period),
      TWO (.evenField r') false 0 (qLs (r', false)) (qLineExp (UCk (.evenField r')).1))
    (twOF : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀) (r' : Fin Lf.period) (o : Bool),
      TWO (.oddField r' o) false 0 (qLs (r', !o)) (qLineExp (UCk (.oddField r' o)).1))
    (twOL : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀) (r' : Fin Lf.period) (o : Bool),
      TWI (.oddLeaf r' o) true 1 (qRs (r', o)) (qLineExp (UCk (.oddLeaf r' o)).1))
    (twEXl : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀) (ℓ : LineLetter Lf.period) (o : Bool),
      TWO (.exch ℓ o) false 0 (qLs ℓ) (qLineExp (UCk (.exch ℓ o)).1))
    (twEXr : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀) (ℓ : LineLetter Lf.period) (o : Bool),
      TWO (.exch ℓ o) true 0 (qRs ℓ) (qLineExp (UCk (.exch ℓ o)).2))
    (twBK : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀)
      (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀),
      TWO (.block w) false ((PRo).words w).length (qLB w) (qLineExp (UCk (.block w)).1))
    (twEDl : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀) (o : Bool),
      TWO (.edge o) false 0 (qLE o) (qEdgeExp (UCk (.edge o)).1))
    (twEDr : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀) (o : Bool),
      TWO (.edge o) true 0 (qRE o) (qEdgeExp (UCk (.edge o)).2))
    {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀) (c : Fin (physTables T R).signature.coupons)
    (r : TagRefs) (hp : ¬ PlainBitRole (physRoleOf T R c)) :
    ∀ rl ∈ roleRels PRo (uC (Fin.castAdd _ c) (refConfig (List.ofFn t, List.ofFn t) r) b d) (physRoleOf T R c),
      KHolds Cq sec rS (liveFam (fullCoords PΦ PL) live (inp := fun a : RefAtom PSig => (PSig).input a.1)
        (out := fun a => (PSig).output a.1) (PKF t) (Fin.castAdd _ c, r) b d) rl := by
  intro rl hrl
  obtain ⟨k, rfl⟩ : ∃ k, (PRo).coupon k = c := ⟨_, physRoles_coupon_roleOf T R c⟩
  rw [physRoles_roleOf_coupon] at hp hrl
  have K := fun rl h => cutQ_kHolds_cfg I R hR C₀ O hO RQℓ hRQℓ RQ h_rq hzero e qL qR Γc Pt hPj hLG t b d k r rl h
  have TO := fun Ht P Q e' m m' hlaw hFo =>
    cutQ_gHolds_twOut I R hR C₀ RQℓ hRQℓ RQ h_rq hzero e qL qR Γc Pt hPj hcomm t b d k r Ht P Q e' m m' hlaw hFo
  have PL0 := fun P m => cutQ_twOut_plain I R hR C₀ RQℓ hRQℓ e qL qR Γc Pt hPj hcomm t b d k r P m
  cases k with
  | evenField r' =>
    simp only [roleRels, pairRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl
    · exact K _ (TO (qLs (r', false)) false false _ 0 1 (fun h => (hEF R r' h b d).1) (twEF t r b d r'))
    · exact K _ (TO (cond true qR qL) true true 0 0 1 (fun h => (hEF R r' h b d).2) (PL0 true 0))
  | oddField r' o =>
    simp only [roleRels, pairRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl
    · exact K _ (TO (qLs (r', !o)) false false _ 0 1 (fun h => (hOF R r' o h b d).1) (twOF t r b d r' o))
    · exact K _ (TO (cond true qR qL) true true 0 0 1 (fun h => (hOF R r' o h b d).2) (PL0 true 0))
  | exch ℓ o =>
    simp only [roleRels, pairRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl
    · exact K _ (TO (qLs ℓ) false false _ 0 1 (fun h => (hEX R ℓ o h b d).1) (twEXl t r b d ℓ o))
    · exact K _ (TO (qRs ℓ) true true _ 0 1 (fun h => (hEX R ℓ o h b d).2) (twEXr t r b d ℓ o))
  | block w =>
    simp only [roleRels, pairRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl
    · exact K _ (TO (qLB w) false false _ _ 0 (fun h => (hBK R w h b d).1) (twBK t r b d w))
    · exact K _ (TO (cond true qR qL) true true 0 _ 0 (fun h => (hBK R w h b d).2) (PL0 true _))
  | oddLeaf r' o =>
    simp only [roleRels, List.mem_singleton] at hrl
    subst hrl
    exact K _ (cutQ_gHolds_twIn I R hR C₀ RQℓ hRQℓ RQ h_rq hzero e qL qR Γc Pt hPj hcomm t b d _ r (qRs (r', o))
      false true _ 1 1 (fun h => hOL R r' o h b d) (twOL t r b d r' o))
  | edge o =>
    simp only [roleRels, pairRels, List.mem_cons, List.not_mem_nil, or_false] at hrl
    rcases hrl with rfl | rfl
    · exact K _ (cutQ_gHolds_twOutZ I R hR C₀ RQℓ hRQℓ RQ h_rq hzero e qL qR Γc Pt hPj hcomm qG hZG t b d _ r
        (qLE o) false true _ 0 0 (fun h => (hED R o h b d).1) (twEDl t r b d o))
    · exact K _ (cutQ_gHolds_twOutZ I R hR C₀ RQℓ hRQℓ RQ h_rq hzero e qL qR Γc Pt hPj hcomm qG hZG t b d _ r
        (qRE o) true false _ 0 0 (fun h => (hED R o h b d).2) (twEDr t r b d o))
  | root => exact absurd trivial hp
  | copy => exact absurd trivial hp
  | counit => exact absurd trivial hp
  | split _ => exact absurd trivial hp
  | cup _ => exact absurd trivial hp
  | cap _ => exact absurd trivial hp
  | swap _ _ => exact absurd trivial hp

set_option linter.unusedVariables false in
/-- **The output projector of an even field** is the projector of the tag of its second reference at its output
`A`. -/
theorem cutQ_OPj_evenField (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x))
      (Fin (pdim PΦ PL x)) ℂ) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (r' : Fin Lf.period) :
    (OPj t) (Fin.castAdd _ ((PRo).coupon (.evenField r')), r) =
      PosFam.single 0 (fun x => ptAt PΦ PL Pt (List.ofFn t) x r.2.1.2) * 1 := by
  simp only [outProj, Fin.addCases_left, physRoles_roleOf_coupon]
  rfl

/-- An operator at the head of a word given by an equation. -/
theorem shapeAt_zero_smul_of_eq {u : List (Fin (physTables T R).letters)} (x : Fin (physTables T R).letters)
    (u' : List (Fin (physTables T R).letters)) (hw : u = x :: u')
    (H H' : ∀ y : Fin (physTables T R).letters, ∀ a b : I.J₀,
      Matrix (LabelledSuperFibre.Idx PΦ (.letter (PL y)) a b) (LabelledSuperFibre.Idx PΦ (.letter (PL y)) a b) ℂ)
    (a c : I.J₀) (κ : ℂ) (h : ∀ j, Nonempty (LabelledSuperFibre.Idx PΦ (ofList PL u') j c) → H x a j = κ • H' x a j) :
    shapeAt PΦ PL H u 0 a c = κ • shapeAt PΦ PL H' u 0 a c := by
  subst hw
  exact shapeAt_cons_zero_smul PΦ PL H H' x u' a c κ h

/-- **The twist relation at a one-letter output port read on its block**: when the output word is the sort letter `x`
alone and its projector the projector of the tag `tg` there, the twist relation holds when on the block of the outer
labels the untwisted generator times the component of the controlled projector at the tag is `iPow e'` times the
component times the twisted generator. -/
theorem cutQ_twOut_single (qL qR : LetterOps (Rg := I.Rg))
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)) (P : Bool) (m : ℕ)
    (Ht : LetterOps (Rg := I.Rg)) (e' : Fin 4) {kt : ℕ} (t : Fin kt → Fin I.D) (r : TagRefs) (b d : I.J₀)
    (x : Fin (physTables T R).letters) (hx : IsSortT PRo x) (tg : ℕ)
    (hw : WO = [x])
    (hOPj : (OPj t) ATk = PosFam.single 0 (fun y => ptAt PΦ PL Pt (List.ofFn t) y tg) * 1)
    (hm : m = 0)
    (hblk : cond P qR qL (PL x) () 0 0 b d *
        codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b d (e ((List.ofFn t).getD tg 0)) =
      iPow e' • (codeCompOf C₀ ⟨RQℓ x, (hRQℓ x).mem⟩ b d (e ((List.ofFn t).getD tg 0)) *
        Ht (PL x) () 0 0 b d)) :
    CutQTwOut I R hR qL qR Pt k P m Ht e' t r b d := by
  subst hm
  have hPl := cutQ_ptLabels I R hR C₀ RQℓ hRQℓ e Pt hPj t
  unfold CutQTwOut
  rw [hOPj, mul_one]
  refine twist_of_shape PΦ PL _ 0 (GGn P) GTw (fun y => ptAt PΦ PL Pt (List.ofFn t) y tg)
    (fun y s s' h => (HQ).gaugeGens_labels PRo PσL _ P y s s' h)
    (fun y s s' h => (HQ).gaugeGens_labels PRo PσL _ false y s s' h)
    (fun y s s' h => hPl y tg s s' h) b d (iPow e') ?_
  refine shapeAt_zero_smul_of_eq I R hR x [] hw _ _ b d (iPow e') fun j hj => ?_
  obtain rfl : j = d := by
    by_contra hjd
    obtain ⟨q⟩ := hj
    have h0 := LabelledSuperFibre.unit_dim PΦ j d
    simp only [hjd, ↓reduceIte] at h0
    exact (Fintype.card_eq_zero_iff.mp h0).false q
  have hPm : ptAt PΦ PL Pt (List.ofFn t) x tg = letterBlocksOp PΦ PL (fun y a c => V (PL y) a c *
      codeCompOf C₀ ⟨RQℓ y, (hRQℓ y).mem⟩ a c (e ((List.ofFn t).getD tg 0)) * (V (PL y) a c)ᴴ) x := by
    have h1 := physPj_gauge_blocks T R (cutPalB I.toCutPalData) I.Pp GG C₀ RQℓ hRQℓ e t x hx tg
    rw [hPj] at h1
    exact h1
  have hcol : ∀ H : ∀ y : Fin (physTables T R).letters, ∀ a c : I.J₀,
      Matrix (LabelledSuperFibre.Idx PΦ (.letter (PL y)) a c) (LabelledSuperFibre.Idx PΦ (.letter (PL y)) a c) ℂ,
      (letterCol PΦ PL x b j)ᴴ * letterBlocksOp PΦ PL H x * letterCol PΦ PL x b j = H x b j := fun H =>
    congrFun (congrFun (congrFun (colBlocks_letterBlocksOp H) x) b) j
  have hU := ((HQ).unitary (PL x) b j).1
  have hcm : ∀ A B : Matrix (I.Rg.Idx (.letter (PL x)) b j) (I.Rg.Idx (.letter (PL x)) b j) ℂ,
      V (PL x) b j * A * (V (PL x) b j)ᴴ * (V (PL x) b j * B * (V (PL x) b j)ᴴ) =
        V (PL x) b j * (A * B) * (V (PL x) b j)ᴴ := fun A B => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V (PL x) b j)ᴴ (V (PL x) b j), hU, Matrix.one_mul]
  show (letterCol PΦ PL x b j)ᴴ * (GGn P x * ptAt PΦ PL Pt (List.ofFn t) x tg) * letterCol PΦ PL x b j =
    iPow e' • ((letterCol PΦ PL x b j)ᴴ * (ptAt PΦ PL Pt (List.ofFn t) x tg * GTw x) * letterCol PΦ PL x b j)
  rw [hPm]
  simp only [CutGaugeQ.gaugeGens]
  rw [letterBlocksOp_mul, letterBlocksOp_mul, hcol, hcol, hcm, hcm, hblk, Matrix.mul_smul, Matrix.smul_mul]

end TwistLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
