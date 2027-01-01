module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitAt
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The data of the bit split of type Q at the cut

Lemmas 17.26 and 17.27 (the blocks of type Q).

The data of the bit split of type Q at the cut (`CutQSplitData`) are the involution and square laws of the odd
generators of the gauge, the tags and line bits read by the cells, the letter operators, gradings and projectors of
the tags, and the laws of `cutQSplitAt`. They give the coordinates `cutQCoordsOf` and the split `cutQSplitAt`
(`CutQSplitData.coords`, `CutQSplitData.split`).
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

section SplitData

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


open scoped Notation.PΦ_3 SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2 Notation.PEx
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam_2

set_option maxHeartbeats 800000 in
/-- **The data of the bit split of type Q at the cut**: the involution and square laws of the left odd generators of
the gauge on `A` and on the typed `X` and its dual, the tags `tg` of `A` and the line bits `uC` read by the cells, the
odd generators `qL`, `qR` and their letter operators `Ggen`, the gradings `Γ`, `Γc`, `γ`, `gl`, the projectors `Pt` of
the tags, the generator `rS` carrying the sign, the edge and line bits `uEt`, the laws of `cutQSplitAt`, the bits
`uEt` read by `uC` at the configurations of the references (`huC`), the sign of `rS` on the odd letters (`hrS`) and
the bit of `A` at a collected block zero (`hublk`), and the blocks of the centre choices of the tags held by the
projectors of the tags on the typed `X` (`hPtX`). -/
structure CutQSplitData where
  hlA2 : ∀ l m, lA l m * lA l m = 1
  hlX2 : ∀ b l m, lX b l m * lX b l m = I.readProjL R (.odd b) l m
  tg : Fin I.D → I.Gy (cutL .even)
  uC : Fin (PSig).coupons → Config I.D → I.J₀ → I.J₀ → Fin 2 × Fin 2
  qL : LetterOps (Rg := I.Rg)
  qR : LetterOps (Rg := I.Rg)
  Ggen : Bool → ∀ x : Fin (physTables T R).letters, Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ
  Γ : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2
  Γc : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2
  γ : ∀ x : Fin (physTables T R).letters, Fin (pdim PΦ PL x) → ZMod 2
  gl : Fin (physTables T R).letters → I.J₀ → ZMod 2
  Pt : ∀ x : Fin (physTables T R).letters, Fin I.D → Matrix (Fin (pdim PΦ PL x)) (Fin (pdim PΦ PL x)) ℂ
  rS : Fin (physTables T R).letters → Bool
  uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin I.D) → RefAtom PSig → I.J₀ → I.J₀ →
    Fin 2 × Fin 2
  hPL : CutQPortLaws (I := I) (R := R) (hQ := hQ) (hlA2 := hlA2) (hlX2 := hlX2) (C₀ := C₀) (O := O) (hO := hO)
    (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (hzero := hzero) (e := e) (qL := qL) (qR := qR)
    (Ggen := Ggen) (Γc := Γc) (rS := rS) (uEt := uEt)
  hPa : CutQParLaws (I := I) (R := R) (hQ := hQ) (hlA2 := hlA2) (hlX2 := hlX2) (C₀ := C₀) (RQℓ := RQℓ)
    (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (e := e) (Γ := Γ) (Γc := Γc) (γ := γ) (gl := gl)
  hFi : CutQFibLaws (I := I) (R := R) (hQ := hQ) (C₀ := C₀) (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq)
    (e := e) (Pt := Pt)
  hEn : CutQEntryLaws (I := I) (R := R) (hQ := hQ) (C₀ := C₀) (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq)
  hSe : CutQSecLaws (I := I) (R := R) (hQ := hQ) (hlA2 := hlA2) (hlX2 := hlX2) (C₀ := C₀) (RQℓ := RQℓ)
    (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (e := e) (tg := tg) (uC := uC) (Pt := Pt) (rS := rS)
  hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) (a : RefAtom PSig)
    (b c : I.J₀) (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
    (¬ AllLive (fullCoords PΦ PL) (cutQCoordsOf I R hQ hlA2 hlX2).live ((PSig).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) (cutQCoordsOf I R hQ hlA2 hlX2).live ((PSig).input a.1) i) →
      (PFam G t) a b c j i = 0
  huc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) c (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      ∀ b d, uEt G t (c, r) b d = uEt G t (c, r') b d
  hup : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin I.D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      ∀ b d, uEt G z (forgetL a) b d = uEt G z' (forgetL a) b d
  hIK : Complex.I ∈ RingHom.fieldRange R.L.complexEmbedding
  huC : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin I.D) (a : RefAtom PSig)
    (b d : I.J₀), uEt G t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d
  hrS : ∀ b, rS ((physRoles T R).letter (.odd b)) = b
  hublk : ∀ (w : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀) (τ : Config I.D) (b c : I.J₀),
    (uC (Fin.castAdd (physTables T R).letters ((physRoles T R).coupon (.block w))) τ b c).1 = 0
  hPtX : haveI : Nonempty I.Blk := ⟨(I.blkOf (I.tagIx (compiledLetterIdx Lf.period .even) 0)).1⟩
    ∀ (b : Bool) (v : Fin I.D) (t : Fin (pdim PΦ PL ((physRoles T R).letter (.odd b)))),
      InSupp (Pt ((physRoles T R).letter (.odd b)) v) t →
        (coreT I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) (physLetterT T R)
          (mergeAX (physRoles T R) (physLetterT T R) (fun l m c => some (famA l m c, multA l m c))
            (fun _ _ _ _ => none) none)
          (mergeAX (physRoles T R) (physLetterT T R) (fun l m c => I.blkOf (famA l m c)) blkX
            (Classical.arbitrary (I.Blk × I.Blk)))
          (mergeAX (physRoles T R) (physLetterT T R) (fun _ _ _ => Fin.last _)
            (fun b l m c => (multX b l m c).castSucc) (Fin.last _)) _ t).2.2.1 = I.blkXv b v

variable {I R hQ C₀ O hO RQℓ hRQℓ RQ h_rq hzero e}

/-- **The coordinates of type Q of split data** (`cutQCoordsOf`). -/
abbrev CutQSplitData.coords (d : CutQSplitData I R hQ C₀ O hO RQℓ hRQℓ RQ h_rq hzero e) :
    CutQCoords T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) (cutLB T R) (D := I.D) :=
  cutQCoordsOf I R hQ d.hlA2 d.hlX2

/-- **The bit split of type Q of split data** (`cutQSplitAt`). -/
abbrev CutQSplitData.split (d : CutQSplitData I R hQ C₀ O hO RQℓ hRQℓ RQ h_rq hzero e) :
    CutQSplit T R (cutPalB I.toCutPalData) I.Pp (FibreGauge.ofLetters I.Rg V hQ.unitary) C₀ O hO RQℓ hRQℓ RQ h_rq
      (gRZ T R I.toCutPalData.Z) (gRZ_rRealB I.toCutPalData T R) hzero e I.tagTr I.lineR d.coords :=
  cutQSplitAt I R hQ d.hlA2 d.hlX2 C₀ O hO RQℓ hRQℓ RQ h_rq hzero e d.tg d.uC d.qL d.qR d.Ggen d.Γ d.Γc d.γ d.gl d.Pt
    d.rS d.uEt d.hPL d.hPa d.hFi d.hEn d.hSe d.hlive d.huc d.hup d.hIK

end SplitData

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
