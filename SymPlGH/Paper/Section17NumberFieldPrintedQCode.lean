module

public import SymPlGH.Paper.Section17NumberFieldPrintedQForm
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTablesC

/-!
# Lemma 17.29 (b) at the cut: the split and the local bit forms of the indexed codes

At the tables of type Q at the cut at the sectors read off the configurations, the local matrix of every indexed code
is the sum over the twist of the split Kronecker products of its matrix parts and its bit parts (`qMatUE_split`),
and at a good code its bit part has the local phase form of the cell of its code (`qLocalForm_qBtCEC`):
`cutQCode_split_localForm`. These are the data of every atom of the label data at the cut, for all good codes and not
only those of one expression.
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
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section CutQCodes

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo Notation.PEx
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam Notation.PSig_2
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFL Notation.SqG Notation.QBfG

set_option quotPrecheck false in
set_option hygiene false in
local notation "NbC" => (cutQNb T R F Pp gg C)

set_option quotPrecheck false in
set_option hygiene false in
local notation "CupEC" => (fun (y : CompiledLetter Lf.period) (l m : J₀) (g : Fin 2) =>
  qRelCupε PRo (sOf_dualL PRo) C.Cq.μx C.spS C.crd (K := R.L.K) rdS C.εS y l m g)

open scoped Notation.PGr

set_option quotPrecheck false in
set_option hygiene false in
local notation "FIT" G:max => (compiledGroupsOf_run_of_correct (PRo).words Lf.toPeriodicLift.period_pos physCollect
  (physCollect_perm T R) (recordTreeCode_correct mapContourProgram G) legsOne_fst_all)

open scoped Notation.DEC Notation.SQ

set_option quotPrecheck false in
set_option hygiene false in
local notation "QCupS" =>
  (qRelCupS (physRoles T R) (sOf_dualL (physRoles T R)) C.Cq.μx C.spS C.crd (K := R.L.K) C.εS)

set_option quotPrecheck false in
set_option hygiene false in
local notation "IdxC" a:max b:max x:max o:max => (qIdxCode tagTr lineR (E := fun _ => Unit) (fun _ _ => ())
  (cupSecC PRo εCup) (List.ofFn a, List.ofFn b) x o)


variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C₀ : CodeFibre Pp.fibre Dp) (O : CodeOps F) (hO : OpsLiteral C₀ O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RQ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (h_rq : ∀ x, RReal (F := F) (RQ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (e : Fin D ≃ Fin Dp)

variable (LB : LetterBends PRo F (physLetterT T R))
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {LB} (C : CutQCoords T R F Pp gg LB (D := D))

variable (sec : ∀ x, Fin (C.Cq.dim₀ x) → Fin 2) (rS : Fin (physTables T R).letters → Bool)
  (hμ : ∀ x, C.Cq.μx x = 1 ∨ C.Cq.μx x = 2) (hA : C.Cq.μx ((PRo).letter .even) = 2)
  (hXo : ∀ o, C.Cq.μx ((PRo).letter (.odd o)) = 2) (hL : ∀ r b, C.Cq.μx ((PRo).letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX PRo x → sec x t = 0)
  (offK : NonemptyConnectedPublicGraphInput → Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin D) → RefAtom PSig → J₀ → J₀ →
    Fin 2 × Fin 2)
  (hpar : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀)
    (j : WordIdx C.Cq.dim₀ ((PSig).output a.1)) (i : WordIdx C.Cq.dim₀ ((PSig).input a.1))
    (y : WordIdx C.Cq.μx ((PSig).output a.1) × WordIdx C.Cq.μx ((PSig).input a.1)),
    bitBlk C.Cq.sp ((PFL G t) a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((PSig).output a.1) ((PSig).input a.1) y = offK G a.1 b c)
  (hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀) (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
    (¬ AllLive (fullCoords PΦ PL) C.live ((PSig).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) C.live ((PSig).input a.1) i) → (PFam G t) a b c j i = 0)
  (hfib : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (p : Path J₀ ((PSig).input a.1)) (q : Path J₀ ((PSig).output a.1)),
    q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p ≠ some q →
    fibreBlkK (fullCoords PΦ PL) (PFam G t) a p q = 0)
  (hΨc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) c (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      (PFam G t) (c, r) = (PFam G t) (c, r'))
  (huc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) c (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      ∀ b d, uEt G t (c, r) b d = uEt G t (c, r') b d)
  (hΨp : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      (PFam G z) (forgetL a) = (PFam G z') (forgetL a))
  (hup : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      ∀ b d, uEt G z (forgetL a) b d = uEt G z' (forgetL a) b d)
  (hIK : Complex.I ∈ RingHom.fieldRange R.L.complexEmbedding)
  (hK : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀)
    (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
    (PFam G t) a b c j i ∈ R.L.complexEmbedding.range)



variable (Q : CutQEpsSplit (T := T) (R := R) (F := F) (Pp := Pp) (gg := gg) (C₀ := C₀) (O := O) (hO := hO)
  (RQℓ := RQℓ) (hRQℓ := hRQℓ) (RQ := RQ) (h_rq := h_rq) (gR := gR) (hgR := hgR) (hzero := hzero) (e := e) (C := C)
  (sec := sec) (rS := rS) (uEt := uEt))
  (offK₀ : Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (hoffK : ∀ G, offK G = offK₀)
  (uC : Fin (PSig).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (huC : ∀ G t (a : RefAtom PSig) b d, uEt G t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d)
  (εCup : ∀ a' : Fin (physTables T R).letters, Config D → J₀ → LabVal D (1 + 2 * Lf.period) →
    LabVal D (1 + 2 * Lf.period) → SecW PRo [qDualLetter PRo a', a'] [])
  (rdS : ∀ y, Fin (C.sd ^ sOf PRo y) → Fin 2)
  (hW : ∀ x l l' c t, C.Q.W₀ C.crd x l l' c t ≠ 0 → rdS x c = sec x t)
  (hdual : ∀ x c, rdS ((PRo).letter (CompiledLetter.dualL x)) (relPartner PRo (sOf_dualL PRo) C.crd x c) =
    rdS ((PRo).letter x) c)
  (h0 : ∀ y c, ¬ QIsX PRo y → rdS y c = 0)
  (hσc : ∀ z, R.L.complexEmbedding (R.σ z) = star (R.L.complexEmbedding z))
  (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I)
  (hrS : ∀ b, rS ((PRo).letter (.odd b)) = b)

set_option maxHeartbeats 2000000 in
include hW hdual h0 hσc hRI hrS hoffK huC in
open Classical in
/-- **The split and the local bit form of every good indexed code at the cut** (Lemma 17.29 (b), Clifford summands):
the local matrix of the code at its index read off the configuration is the sum over the twist of the split Kronecker
products of its matrix parts and its bit parts, and its bit parts have the local phase form of the cell of the code. -/
theorem cutQCode_split_localForm (G : NonemptyConnectedPublicGraphInput) (a b : Fin (tagCount (PEx G)) → Fin D)
    (x : J₀) (o : QCode (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period))
    (hg : CodeGood (T := physTables T R) (N := Lf.period) o) :
    qMatUE PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit) (fun t pa => (QBfG G) t pa.1) (CupEC) R.σ a b x
        ⟨o, IdxC a b x o⟩ =
      ∑ τ, krW C.spS (qM₀CE PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit) R.σ (sOf PRo)
          (fun t pa => qM₀TableK (C.Q.W₀ C.crd) R.L.complexEmbedding (SqG G t) pa.1)
          (fun y l m g τ => qRelM₀ε PRo (sOf_dualL PRo) C.crd (K := R.L.K) rdS C.εS y l m g τ) a b x
          ⟨o, IdxC a b x o⟩ τ)
        (qBtCE PRo (physRoleOf T R) tagTr lineR R.σ (fun t pa => qBitTableK R.L.complexEmbedding (SqG G t) pa.1)
          (fun y _ _ g τ => qRelBtε PRo C.Cq.μx (K := R.L.K) y g τ) a b x ⟨o, IdxC a b x o⟩ τ) ∧
    QLocalForm (NbC) (cutQBx T R F Pp gg C hμ) (sqrtNegOne R.f)
      (qBtCE PRo (physRoleOf T R) tagTr lineR R.σ (fun t pa => qBitTableK R.L.complexEmbedding (SqG G t) pa.1)
        (fun y _ _ g τ => qRelBtε PRo C.Cq.μx (K := R.L.K) y g τ) a b x ⟨o, IdxC a b x o⟩)
      (qTabQ (tagSteps tagTr) (codeTrOf lineR)
        (cutQCellFC T R F Pp gg tagTr lineR C rS offK₀ uC εCup Q.εC) x (List.ofFn a, List.ofFn b) o) := by
  refine ⟨qMatUE_split PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit) (fun t pa => (QBfG G) t pa.1) (CupEC)
    R.σ (sOf PRo) C.spS (fun t pa => qM₀TableK (C.Q.W₀ C.crd) R.L.complexEmbedding (SqG G t) pa.1)
    (fun t pa => qBitTableK R.L.complexEmbedding (SqG G t) pa.1) (fun _ _ _ _ => rfl)
    (fun y l m g τ => qRelM₀ε PRo (sOf_dualL PRo) C.crd (K := R.L.K) rdS C.εS y l m g τ)
    (fun y _ _ g τ => qRelBtε PRo C.Cq.μx (K := R.L.K) y g τ)
    (fun y l m g => qRelCupε_split PRo (sOf_dualL PRo) C.Cq.μx C.spS C.crd (K := R.L.K) rdS C.εS y l m g)
    a b x ⟨o, IdxC a b x o⟩, ?_⟩
  exact qLocalForm_qBtCEC PRo (physRoleOf T R) tagTr lineR (NbC) (cutQBx T R F Pp gg C hμ) (sqrtNegOne R.f) R.σ
    (fwdC PRo rS (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) uC Q.εC offK₀)
    (AccCell (tagSteps tagTr) PRo (physRoleOf T R) lineR) (cupTε PRo (NbC) εCup) (physRoles_coupon_roleOf T R)
    (E := fun _ => Unit) (fun _ _ => ()) (cupSecC PRo εCup)
    (fun t pa => qBitTableK R.L.complexEmbedding (SqG G t) pa.1)
    (fun y _ _ g τ => qRelBtε PRo C.Cq.μx (K := R.L.K) y g τ)
    (fun t a' _ p q => by
      have h := qLocalForm_qBitTableKC PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R) sec
        hsec0 (offK G) (NbC) (cutQBx T R F Pp gg C hμ) (fun _ => rfl) (cutQ_hbxv T R F Pp gg C hμ)
        R.L.complexEmbedding (sqrtNegOne R.f) (sqrtNegOne_spec hRI) uC Q.εC (fun _ => Q.εOf) (fun t => PFL G t) (uEt G)
        Q.secA (fun _ => Q.hsecA) (Q.hXT G) (hpar G) (huC G) (Q.hεC G) t a' p q
      have e : atomCellε PRo rS (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) (offK G) uC a'.1
          (refConfig (List.ofFn t, List.ofFn t) a'.2) (p 0) (p (Fin.last ((PSig).input a'.1).length))
          (epsRaw (Q.εC a'.1 (refConfig (List.ofFn t, List.ofFn t) a'.2) (p 0)
            (p (Fin.last ((PSig).input a'.1).length)))) =
          fwdC PRo rS (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) uC Q.εC offK₀ a'.1
            (refConfig (List.ofFn t, List.ofFn t) a'.2) (p 0) (p (Fin.last ((PSig).input a'.1).length)) := by
        rw [hoffK G]
      rw [e] at h
      exact h)
    (fun t k r p => hacc_accCell (tagSteps tagTr) PRo (physRoleOf T R) lineR t k r p)
    (fun a' τc l v₀ v₁ p q => hcupB_cupCellε PRo (NbC) (cutQBx T R F Pp gg C hμ) (fun _ => rfl)
      (cutQ_hbxv T R F Pp gg C hμ) hμ R.L.complexEmbedding (sqrtNegOne R.f) (sqrtNegOne_spec hRI) εCup a' τc l v₀ v₁
      p q)
    (sqrtNegOne_sq hRI) (conj_sqrtNegOne hRI R.σ hσc) a b x o hg

end CutQCodes

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
