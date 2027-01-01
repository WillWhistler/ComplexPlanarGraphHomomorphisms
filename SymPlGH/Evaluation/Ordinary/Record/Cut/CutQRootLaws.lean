module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQPortLawsOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTagLaws
public import SymPlGH.Evaluation.Ordinary.Record.Q.QPlainKHolds
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The port law of the root at every tuple of tags at the type-Q cut

See Section 17.

The fibre family of the atoms at any tuple of tags is the configured family of the projectors of the tags
(`phys_h_leg_g` with the reader projectors those of the tags, `cutQ_hPj`; `cutQ_kron_cfg`). The root is a plain role, so
its unit law with the odd generators gives its port law on the live coordinates at every tuple of tags
(`kHolds_plainRole_live`), with the letter operators of the generators read through the letter columns (`cutQ_hcolG`),
keeping the labels (`cutQ_hGl`), the grading diagonal, commuting with the reader projectors (`hcomm`) and restricting on
the live coordinates to the generators (`hLG`): the hypothesis `hXTroot` of the split data (`cutQ_hXTroot`).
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

section RootLaws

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

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.HQ_2
  Notation.GG_2 Notation.PΦ_4 Notation.PC_PKs_etc Notation.PSig_2 Notation.HS

/-- **The fibre family of the atoms at a tuple of tags is the configured family of projectors of the tags**, when the
reader projectors are those of the tags (`hPj`). -/
theorem cutQ_kron_cfg
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    {kt : ℕ} (t : Fin kt → Fin I.D) :
    kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
      (fun a => (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKs a).idx))) =
    kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
      (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt (List.ofFn t)) (ptAt PΦ PL Pt (List.ofFn t))
        (FamR (List.ofFn t))) := by
  congr 1
  funext a
  rw [phys_h_leg_g T R (cutPalB I.toCutPalData) PΦ PC O RQℓ hRQℓ RQℓ hRQℓ (gRZ T R I.toCutPalData.Z)
    (gRZ_rRealB I.toCutPalData T R) hzero RdF RQ h_rq hO.gauge e (fun _ _ _ _ => rfl) t a, hPj]

include hO hzero in
open Classical in
/-- **The port law of the root holds at the summed sectors at every tuple of tags** (the hypothesis `hXTroot`). -/
theorem cutQ_hXTroot (qL qR : LetterOps (Rg := I.Rg)) (Γc : ∀ x : Fin (physTables T R).letters,
      Fin (pdim PΦ PL x) → ZMod 2)
    (hroot : UnitLawRoot T I.Pp qL qR) (hcounit : UnitLawCounit T I.Pp qL qR)
    (hcopy : UnitLawCopy T I.Pp qL qR) (hsplit : UnitLawSplit T I.Pp qL qR) (hcup : UnitLawCup T I.Pp qL qR)
    (hcap : UnitLawCap T I.Pp qL qR)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (hcomm : ∀ {kt : ℕ} (z : Fin kt → Fin I.D) (t' : ℕ), GLetterComm (fullCoords PΦ PL)
      ((HQ).gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m)) (fun x => gradingOp (Γc x))
      fun x => physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z x t')
    (rS : Fin (physTables T R).letters → Bool)
    (hLG : LiveGens (fullCoords PΦ PL) ((HQ).gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m))
      (fun x => gradingOp (Γc x)) ((HQ).LiveKG PRo PσL) ((HQ).qCoordsQ PRo PσL hlA2 hlX2 HS)
      (fun x t => (HQ).qSecQ PRo PσL hlA2 hlX2 HS x t + (HQ).qSecA PRo PσL hlA2 hlX2 HS x t) rS)
    (z : List (Fin I.D)) (refs : TagRefs) (b c : I.J₀) :
    KHolds ((HQ).qCoordsQ PRo PσL hlA2 hlX2 HS)
      (fun x t => (HQ).qSecQ PRo PσL hlA2 hlX2 HS x t + (HQ).qSecA PRo PσL hlA2 hlX2 HS x t) rS
      (fun j i => kronFam PΦ PL
        (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
        (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt z) (ptAt PΦ PL Pt z) (FamR z))
        (Fin.castAdd (physTables T R).letters ((PRo).coupon .root), refs) b c
        (embW (liveEmb (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL)) _ j)
        (embW (liveEmb (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL)) _ i))
      (.out false true 0 0 0) := by
  have h := kHolds_plainRole_live (T := T) (R := R) (Pp := I.Pp) (gg := GG) (hzero := hzero) (C := PC) (O := O)
    (hO := hO.gauge) (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (e := e) (qL := qL) (qR := qR)
    (Ggen := (HQ).gaugeGens PRo PσL (fun Q y l m => cond Q qR qL y () 0 0 l m)) (Zpar := fun x => gradingOp (Γc x))
    (hcolG := fun Q x a b => cutQ_hcolG I R hR qL qR Q x a b) hroot hcounit hcopy hsplit hcup hcap
    (cutQ_hGl I R hR _) (fun x s s' h => by
      by_cases hs : s = s'
      · rw [hs]
      · exact absurd (diagonal_apply_ne _ hs) h) hcomm hLG (0, 0) .root
    trivial z.get refs b c (.out false true 0 0 0) (by simp [roleRels])
  rw [cutQ_kron_cfg I R hR C₀ O hO RQℓ hRQℓ RQ h_rq hzero e Pt hPj z.get, List.ofFn_get] at h
  exact h

open Classical in
/-- **The port laws of a collected block hold at the summed sectors at every tuple of tags** (the hypothesis `hXTblk`),
from the port laws of the roles with a twisted generator at every tuple of tags with the line bits `uC` read off the
configuration (`htwG`). -/
theorem cutQ_hXTblk (rS : Fin (physTables T R).letters → Bool)
    (uC : Fin (PSig).coupons → Config I.D → I.J₀ → I.J₀ → Fin 2 × Fin 2)
    (Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ)
    (hPj : ∀ {k : ℕ} (z : Fin k → Fin I.D),
      physPj T R (cutPalB I.toCutPalData) PΦ PC RQℓ hRQℓ e z = ptAt PΦ PL Pt (List.ofFn z))
    (htwG : ∀ {kt : ℕ} (t : Fin kt → Fin I.D) (b d : I.J₀) (c : Fin (physTables T R).signature.coupons)
      (r : TagRefs), ¬ PlainBitRole (physRoleOf T R c) →
      ∀ rl ∈ roleRels PRo (uC (Fin.castAdd _ c) (refConfig (List.ofFn t, List.ofFn t) r) b d) (physRoleOf T R c),
        KHolds ((HQ).qCoordsQ PRo PσL hlA2 hlX2 HS)
          (fun x t => (HQ).qSecQ PRo PσL hlA2 hlX2 HS x t + (HQ).qSecA PRo PσL hlA2 hlX2 HS x t) rS
          (liveFam (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL) (inp := fun a : RefAtom PSig => (PSig).input a.1)
            (out := fun a => (PSig).output a.1)
            (kronFam PΦ PL (inp := fun a : RefAtom PSig => (PSig).input a.1)
              (out := fun a : RefAtom PSig => (PSig).output a.1)
              (fun a => (PKs a).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKs a).idx))))
            (Fin.castAdd _ c, r) b d) rl)
    (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (z : List (Fin I.D)) (refs : TagRefs) (b c : I.J₀) :
    ∀ r ∈ roleRels PRo (uC (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w)))
      (refConfig (z, z) refs) b c) (.block w),
    KHolds ((HQ).qCoordsQ PRo PσL hlA2 hlX2 HS)
      (fun x t => (HQ).qSecQ PRo PσL hlA2 hlX2 HS x t + (HQ).qSecA PRo PσL hlA2 hlX2 HS x t) rS
      (fun j i => kronFam PΦ PL
        (inp := fun a : RefAtom PSig => (PSig).input a.1) (out := fun a : RefAtom PSig => (PSig).output a.1)
        (cfgFamily PRo (physRoleOf T R) PΦ PL (ptAt PΦ PL Pt z) (ptAt PΦ PL Pt z) (FamR z))
        (Fin.castAdd (physTables T R).letters ((PRo).coupon (.block w)), refs) b c
        (embW (liveEmb (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL)) _ j)
        (embW (liveEmb (fullCoords PΦ PL) ((HQ).LiveKG PRo PσL)) _ i)) r := by
  intro r hr
  have hro : physRoleOf T R ((PRo).coupon (.block w)) = .block w := physRoles_roleOf_coupon T R _
  have h := htwG z.get b c ((PRo).coupon (.block w)) refs (by rw [hro]; exact id) r
    (by rw [hro, List.ofFn_get]; exact hr)
  rw [cutQ_kron_cfg I R hR C₀ O hO RQℓ hRQℓ RQ h_rq hzero e Pt hPj z.get, List.ofFn_get] at h
  exact h

end RootLaws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
