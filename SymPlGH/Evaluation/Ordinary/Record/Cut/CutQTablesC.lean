module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQLive
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitPhaseC
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsSplitLawsC
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQDtX
public import SymPlGH.Evaluation.Ordinary.Record.Q.QEpsOffCC
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCmpSecSupp
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSortReadersAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The tables of type Q at the cut at the sectors read off the configurations

See Lemmas 17.27 and 17.26.

At the bit split of type Q of the fibre family at the sector vectors read off the configurations
(`cutQSplitOfPhaseC`), the cells of the bit tables read the cups off the configurations and the outer labels
(`cutQCellFC`), the offsets and the pins are those of the shifted port laws at the sectors (`cutQOffQC`, `cutQPinQC`),
and every closed expression over atoms carrying good codes has the data of an exterior label at the indices read off
its codes (`cutQLabelDataC`). The local matrices of the coded coupons at these indices are their local matrices
(`qMatUE_coupon`), and the comparisons have the value of the signed relaxed cups when the states of their rotations
are supported on the sectors read off the cups (`value_qCmpExpr_idxS`). So the printed templates carry their label
data up to their values, and the tables of type Q exist at the cut (`cutQTablesOfC`).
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

/-- The atom form of a table is preserved under comapping along the configurations. -/
theorem atomForm_comapC {n : ℕ} {K : Type} [Field K] {A B : Type} {inp out : A → List (Fin n)} {sd : ℕ}
    [NeZero sd] {par : Fin sd → ZMod 2} {s : Fin n → ℕ}
    {M : ∀ a, Matrix (WordIdx (strandDim (d := sd) s) (out a)) (WordIdx (strandDim (d := sd) s) (inp a)) K}
    {prog : A → List (Move K sd)} (h : AtomForm par s M prog) (f : B → A) :
    AtomForm (inp := fun b => inp (f b)) (out := fun b => out (f b)) par s (fun b => M (f b)) (fun b => prog (f b))
    where
  inRange b := h.inRange (f b)
  widthOut b := h.widthOut (f b)
  mat_eq b := h.mat_eq (f b)

section CutQTablesC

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

set_option quotPrecheck false in
set_option hygiene false in
local notation "LabC" G:max a:max b:max x:max ocOf:max hi:max ho:max ex:max mat:max hm:max hg:max hR:max hH:max =>
  (cutQLabelDataC T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR C sec rS hμ hA hXo hL hsec0 offK uEt
    hpar Q offK₀ hoffK uC huC εCup rdS hW hdual h0 hσc hRI hrS G codeLetter par Tab tabQ
    (qAtomQC qT) a b x ocOf hi ho ex mat hm hg hR hH)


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


open Classical

set_option maxHeartbeats 970000 in
open Classical in
/-- **The sector data of the bit split of type Q at the cut**: the sector vectors read off the configurations,
the sectors of `A` and the laws of `cutQSplitOfPhaseC` at them. -/
structure CutQEpsSplit where
  /-- The sector vectors of the coupons read off their configurations and outer labels. -/
  εC : ∀ k : Fin (PSig).coupons, Config D → J₀ → J₀ → SecAtom PRo (k, qNoRefs)
  /-- The sector vectors of the pairs of matrix parts of the atoms. -/
  εOf : ∀ a : RefAtom PSig, WordIdx C.Cq.dim₀ ((PSig).output a.1) → WordIdx C.Cq.dim₀ ((PSig).input a.1) →
      SecAtom PRo a
  /-- The sectors of the coordinates of `A`. -/
  secA : ∀ x, Fin (C.Cq.dim₀ x) → Fin 2
  /-- The sectors of `A` at the positions are those of the sector vectors. -/
  hsecA : ∀ (a : RefAtom PSig) (j : WordIdx C.Cq.dim₀ ((PSig).output a.1))
      (i : WordIdx C.Cq.dim₀ ((PSig).input a.1)),
      (∀ m, posSec secA ((PSig).output a.1) m j = tOε PRo a (εOf a j i) m) ∧
        ∀ m, posSec secA ((PSig).input a.1) m i = tIε PRo a (εOf a j i) m
  /-- The restricted family satisfies the port laws of the atoms at the summed sectors. -/
  hXT : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
      (b c : J₀), ∀ r ∈ atomRels PRo (physRoleOf T R) (fun a' => uEt G t a' b c) a,
        KHolds C.Cq (fun x t => sec x t + secA x t) rS ((PFL G t) a b c) r
  /-- The nonzero bit blocks have the sector vectors read off the configurations. -/
  hεC : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
      (b c : J₀) (j : WordIdx C.Cq.dim₀ ((PSig).output a.1)) (i : WordIdx C.Cq.dim₀ ((PSig).input a.1)),
      bitBlk C.Cq.sp ((PFL G t) a b c) j i ≠ 0 →
        εOf a j i = εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c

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

open Classical in
/-- **The cells of the bit tables at the cut at the sectors read off the configurations**: the phase cells of the
coupons at their sectors and the cells of the cups at the sectors of their legs. -/
abbrev cutQCellFC (εC : ∀ k : Fin (PSig).coupons, Config D → J₀ → J₀ → SecAtom PRo (k, qNoRefs)) :=
  bitCellC PRo tagTr lineR (NbC)
    (fwdC PRo rS (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) uC εC offK₀)
    (AccCell (tagSteps tagTr) PRo (physRoleOf T R) lineR) (cupTε PRo (NbC) εCup)

open Classical in
/-- **The offset program at the cut at the sectors read off the configurations.** -/
abbrev cutQOffQC (εC : ∀ k : Fin (PSig).coupons, Config D → J₀ → J₀ → SecAtom PRo (k, qNoRefs)) :=
  qCellProgram (Fintype.equivFin J₀) (tagSteps tagTr) (codeTrOf lineR) qOffBits
    (offCellC PRo rS tagTr lineR (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) uC (fun _ _ => 0) εC)

open Classical in
/-- **The pin program at the cut at the sectors read off the configurations.** -/
abbrev cutQPinQC (εC : ∀ k : Fin (PSig).coupons, Config D → J₀ → J₀ → SecAtom PRo (k, qNoRefs)) :=
  qCellProgram (Fintype.equivFin J₀) (tagSteps tagTr) (codeTrOf lineR) (optionBitEncoding (finBitEncoding 2))
    (pinCell tagTr lineR (qPinCE PRo (physRoleOf T R) uC εC))

set_option maxHeartbeats 290000 in
include hoffK huC hW hdual h0 hσc hRI hrS in
open Classical in
/-- **The data of an exterior label at the cut at the indices read off the codes** (Lemma 17.27)
of a closed expression over atoms carrying good codes whose local matrices are those of the indexed codes at the
indices read off the codes (`hm`), at the blocks of the split and the cups at the sectors: the bit fields at the
cells, the offsets and the pins at the sectors read off the configurations; the ribbon form and the homogeneity of the
coded atoms at the slot tables `Tab` remain (`hR`, `hH`). -/
def cutQLabelDataC (G : NonemptyConnectedPublicGraphInput)
    {m Rq : ℕ} [NeZero Rq] (codeLetter : Fin m → Fin 4 → Fin m) (par : Fin C.sd → ZMod 2)
    (Tab : Fin m → Matrix (Fin C.sd) (Fin C.sd) R.L.K)
    (tabP : Program (Fin (Fintype.card J₀) × (Fin Rq × Fin ((PSig).coupons + (physTables T R).letters) ×
        ConfigL D (1 + 2 * Lf.period)))
      (Fin m × ZMod 2) (cellLAtBits Rq ((PSig).coupons + (physTables T R).letters) D (1 + 2 * Lf.period)
        (Fintype.card J₀))
      (prodBitEncoding (finBitEncoding m) zBits))
    (atomQ : QCode (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period) →
      List (RefEntryL m Rq ((PSig).coupons + (physTables T R).letters) (1 + 2 * Lf.period) × Bool))
    (a b : Fin (tagCount (PEx G)) → Fin D) (x : J₀) {A : Type}
    {inp out : A → List (Fin (physTables T R).letters)}
    (ocOf : A → QCode (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period))
    (hi : inp = fun c => qInpQ PRo (ocOf c)) (ho : out = fun c => qOutQ PRo (ocOf c))
    (ex : PExpr A inp out [] []) (mat : ∀ c, Matrix (WordIdx C.dQ (out c)) (WordIdx C.dQ (inp c)) R.L.K)
    (hm : ∀ c, HEq (mat c) (qMatUE PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit)
      (fun t pa => (QBfG G) t pa.1) (CupEC) R.σ a b x
      ⟨ocOf c, qIdxCode tagTr lineR (E := fun _ => Unit) (fun _ _ => ()) (cupSecC PRo εCup)
        (List.ofFn a, List.ofFn b) x (ocOf c)⟩))
    (hg : ∀ o : AtomsOf ex, CodeGood (T := physTables T R) (N := Lf.period) (ocOf o.1))
    (hR : AtomForm par (sOf PRo)
      (fun aw => ∑ τ, qWeight (sqrtNegOne R.f) aw.2 τ •
        qM₀CE PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit) R.σ (sOf PRo)
          (fun t pa => qM₀TableK (C.Q.W₀ C.crd) R.L.complexEmbedding (SqG G t) pa.1)
          (fun y l m g τ => qRelM₀ε PRo (sOf_dualL PRo) C.crd (K := R.L.K) rdS C.εS y l m g τ) a b x
          ⟨ocOf aw.1.1, qIdxCode tagTr lineR (E := fun _ => Unit) (fun _ _ => ()) (cupSecC PRo εCup)
            (List.ofFn a, List.ofFn b) x (ocOf aw.1.1)⟩ τ)
      (qAtomProg (fun o : AtomsOf ex => atomQ (ocOf o.1)) (instantiateRefL (tabOfProgramAt tabP (Fintype.equivFin J₀ x))
        (List.ofFn a, List.ofFn b)) codeLetter Tab))
    (hH : ∀ o : AtomsOf ex, ∀ (c : Fin 4), ∀ tb ∈ atomQ (ocOf o.1),
      MoveHomog par (codeMove Tab (qCodeInst (instantiateRefL (tabOfProgramAt tabP (Fintype.equivFin J₀ x))
        (List.ofFn a, List.ofFn b)) codeLetter [c] (tb.1, (tb.2, 0))))) :
    QLabelData (NbC) codeLetter R.L par Tab tabP (sOf PRo) (fun c => atomQ (ocOf c)) ocOf
      (qTabQ (tagSteps tagTr) (codeTrOf lineR)
        (cutQCellFC T R F Pp gg tagTr lineR C rS offK₀ uC εCup Q.εC) x (List.ofFn a, List.ofFn b))
      (qOffAt (cutQOffQC T R F Pp gg tagTr lineR C rS uC Q.εC) (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
      (qPinAt (cutQPinQC T R tagTr lineR uC Q.εC) (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
      (fun o => qChiK PRo (NbC) o.1 o.2.1) (sqrtNegOne R.f) (Fintype.equivFin J₀ x)
      (List.ofFn a, List.ofFn b) ex mat :=
  have hNE : (NbC) ((PRo).letter .even) = 1 := by unfold cutQNb; rw [hA]; rfl
  have hNO : ∀ o, (NbC) ((PRo).letter (.odd o)) = 1 := fun o => by unfold cutQNb; rw [hXo]; rfl
  have hNL : ∀ r b, (NbC) ((PRo).letter (.line r b)) = 0 := fun r b => by unfold cutQNb; rw [hL]; rfl
  have hnb : ∀ y, (NbC) y = 0 ∨ (NbC) y = 1 := fun y => by unfold cutQNb; split_ifs <;> simp
  have hnbX : ∀ y, QIsX PRo y → (NbC) y ≠ 0 := fun y ⟨o, hy⟩ => by rw [hy, hNO]; exact one_ne_zero
  qLabelDataAtEC (ρ := PRo) (roleOf := physRoleOf T R) (tagTr := tagTr) (lineR := lineR) (E := fun _ => Unit)
    (BE := fun t pa => (QBfG G) t pa.1) (cupE := CupEC) (σ := R.σ) (sc := sOf PRo) (spS := C.spS)
    (M₀E := fun t pa => qM₀TableK (C.Q.W₀ C.crd) R.L.complexEmbedding (SqG G t) pa.1)
    (BsE := fun t pa => qBitTableK R.L.complexEmbedding (SqG G t) pa.1) (hBE := fun _ _ _ _ => rfl)
    (cM₀E := fun y l m g τ => qRelM₀ε PRo (sOf_dualL PRo) C.crd (K := R.L.K) rdS C.εS y l m g τ)
    (cBsE := fun y _ _ g τ => qRelBtε PRo C.Cq.μx (K := R.L.K) y g τ)
    (hcupE := fun y l m g => qRelCupε_split PRo (sOf_dualL PRo) C.Cq.μx C.spS C.crd (K := R.L.K) rdS C.εS y l m g)
    (codeLetter := codeLetter) (par := par) (Tab := Tab) (tabP := tabP) (nb := NbC) (atomQ := atomQ)
    (tq := qTabQ (tagSteps tagTr) (codeTrOf lineR)
      (cutQCellFC T R F Pp gg tagTr lineR C rS offK₀ uC εCup Q.εC) x (List.ofFn a, List.ofFn b))
    (offF := qOffAt (cutQOffQC T R F Pp gg tagTr lineR C rS uC Q.εC) (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
    (pinF := qPinAt (cutQPinQC T R tagTr lineR uC Q.εC) (Fintype.equivFin J₀ x) (List.ofFn a, List.ofFn b))
    (χF := fun o => qChiK PRo (NbC) o.1 o.2.1)
    (ι := sqrtNegOne R.f) (eC := fun _ _ => ()) (gC := cupSecC PRo εCup) (rdS := rdS) (rS := rS) (uC := uC)
    (εC := Q.εC) (δcup := fun _ _ => 0) (pinC := qPinCE PRo (physRoleOf T R) uC Q.εC)
    (fwd := fwdC PRo rS (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) uC Q.εC offK₀)
    (acc := AccCell (tagSteps tagTr) PRo (physRoleOf T R) lineR) (cupTC := cupTε PRo (NbC) εCup)
    (hcoup := physRoles_coupon_roleOf T R)
    (coupon_input_le_two PRo (physRoleOf T R) (physRoles_coupon_roleOf T R)) a b x (Fintype.equivFin J₀ x) ocOf hi ho
    ex mat hm hg (cutQBx T R F Pp gg C hμ) hnbX (sqrtNegOne_sq hRI) (conj_sqrtNegOne hRI R.σ hσc)
    (fun t a' p q τ => entrySec_qM₀TableKC PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R)
      sec hsec0 (offK G) R.L.complexEmbedding uC Q.εC (fun _ => Q.εOf) (fun t => PFL G t) (uEt G) Q.secA
      (fun _ => Q.hsecA)
      (Q.hXT G) (hpar G) (huC G) (Q.hεC G) (C.Q.W₀ C.crd) rdS hW t a' p q τ)
    (fun g a' p q τ => entrySec_qRelCupε PRo (sOf_dualL PRo) C.crd (K := R.L.K) rdS C.εS hdual h0 a' g p q τ)
    (fun o => qCellProgram_run_at tagTr lineR qOffBits _ x _ o)
    (fun t a' p q τ => twistFixed_qM₀TableKC PRo rS C.Cq hμ hA hXo hL (physRoleOf T R)
      (physRoles_coupon_roleOf T R) sec hsec0 (offK G) R.L.complexEmbedding uC Q.εC (fun _ => Q.εOf) (fun t => PFL G t)
      (uEt G) Q.secA (fun _ => Q.hsecA) (Q.hXT G) (hpar G) (huC G) (Q.hεC G) (C.Q.W₀ C.crd) t a' p q τ)
    (fun o => qCellProgram_run_at tagTr lineR (optionBitEncoding (finBitEncoding 2)) _ x _ o)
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
    rfl
    (qXdCodesCC PRo rS tagTr lineR (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) uC (fun _ _ => 0) Q.εC offK₀
      (AccCell (tagSteps tagTr) PRo (physRoleOf T R) lineR) (cupTε PRo (NbC) εCup) (qPinCE PRo (physRoleOf T R) uC Q.εC)
      (fun k => atomPin (physRoleOf T R) (fun _ => (0, 0)) (k, qNoRefs) ≠ none) C.Cq.μx (cutQBx T R F Pp gg C hμ)
      (PExpr.liftAtoms ex) (fun o : AtomsOf ex => ocOf o.1) (fun o => congrFun ho o.1) (fun o => congrFun hi o.1)
      _ _ x (List.ofFn a, List.ofFn b) (fun o => qCellProgram_run_at tagTr lineR qOffBits _ x _ (ocOf o.1))
      (fun o => qCellProgram_run_at tagTr lineR (optionBitEncoding (finBitEncoding 2)) _ x _ (ocOf o.1))
      (fun k τc l d => hfwd_fwdC PRo rS (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) uC Q.εC offK₀ hNE hNO hNL
        hnb k τc l d)
      (fun a' _ _ _ _ => qTabLaw_cupCellε PRo rS (NbC) hNE hNO hNL hrS a' _ False)
      (qPinCE_ne_none PRo (physRoleOf T R) uC Q.εC))
    (fun p hp => qXdCodesCC_open PRo rS tagTr lineR (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) uC
      (fun _ _ => 0) Q.εC offK₀ (AccCell (tagSteps tagTr) PRo (physRoleOf T R) lineR) (cupTε PRo (NbC) εCup)
      (qPinCE PRo (physRoleOf T R) uC Q.εC)
      (fun k => atomPin (physRoleOf T R) (fun _ => (0, 0)) (k, qNoRefs) ≠ none) C.Cq.μx (cutQBx T R F Pp gg C hμ)
      (PExpr.liftAtoms ex) (fun o : AtomsOf ex => ocOf o.1) (fun o => congrFun ho o.1) (fun o => congrFun hi o.1)
      _ _ x (List.ofFn a, List.ofFn b) (fun o => qCellProgram_run_at tagTr lineR qOffBits _ x _ (ocOf o.1))
      (fun o => qCellProgram_run_at tagTr lineR (optionBitEncoding (finBitEncoding 2)) _ x _ (ocOf o.1))
      (fun k τc l d => hfwd_fwdC PRo rS (NbC) (physRoleOf T R) (physRoles_coupon_roleOf T R) uC Q.εC offK₀ hNE hNO hNL
        hnb k τc l d)
      (fun a' _ _ _ _ => qTabLaw_cupCellε PRo rS (NbC) hNE hNO hNL hrS a' _ False)
      (qPinCE_ne_none PRo (physRoleOf T R) uC Q.εC) p hp)
    hR hH


variable {m Rq : ℕ} [NeZero Rq] (codeLetter : Fin m → Fin 4 → Fin m) (par : Fin C.sd → ZMod 2)
  (Tab : Fin m → Matrix (Fin C.sd) (Fin C.sd) R.L.K)
  (qT : Bool × Fin ((PSig).coupons + (physTables T R).letters) → List (LocalEntry m Rq × Bool))
  (tabQ : Program (Fin (Fintype.card J₀) × (Fin Rq × Fin ((PSig).coupons + (physTables T R).letters) ×
        ConfigL D (1 + 2 * Lf.period)))
      (Fin m × ZMod 2) (cellLAtBits Rq ((PSig).coupons + (physTables T R).letters) D (1 + 2 * Lf.period)
        (Fintype.card J₀))
      (prodBitEncoding (finBitEncoding m) zBits))
  (hs : ∀ x, 0 < sOf PRo x)
  (Good : QCode (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period) → Prop)
  (hGoodK : ∀ (b : Bool) (k : Fin (PSig).coupons) (rs : TagRefsL (1 + 2 * Lf.period)),
    CodeGood (T := physTables T R) (N := Lf.period) (b, Fin.castAdd (physTables T R).letters k, rs) →
      SortReaders PRo (Fin.castAdd (physTables T R).letters k, rs) →
        Good (b, Fin.castAdd (physTables T R).letters k, rs))
  (hGoodCmp : ∀ (Lx Ux : List (CompiledLetter Lf.period × LabRef (1 + 2 * Lf.period)))
    (r : List (CompiledLetter Lf.period))
    (P : RefExprL PSig (1 + 2 * Lf.period) [] ((Lx.map Prod.fst ++ Ux.map Prod.fst ++ r).map (PRo).letter)),
    ∀ o ∈ PExpr.atoms (qCmpExpr PRo Lx Ux r P), CodeGood (T := physTables T R) (N := Lf.period) o →
      SortReaders PRo o.2 → Good o)
  (hHcode : ∀ (z : List (Fin D) × List (Fin D)) (j : Fin (Fintype.card J₀))
    (o : QCode (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period)), Good o →
    ∀ (c : Fin 4), ∀ tb ∈ qAtomQC qT o,
      MoveHomog par (codeMove Tab (qCodeInst (instantiateRefL (tabOfProgramAt tabQ j) z) codeLetter [c]
        (tb.1, (tb.2, 0)))))

set_option maxHeartbeats 330000 in
include hoffK huC hW hdual h0 hσc hRI hrS hs hGoodK hGoodCmp hHcode in
open Classical in
/-- **The tables of type Q at the cut at the sectors read off the configurations** (Lemmas 17.27 and 17.26, Clifford
summands): at the bit split at the sector vectors `εC`, the slot tables of a T-frame whose atoms have the ribbon form
at the good codes at the indices read off the codes (`hRcode`) and homogeneity (`hHcode`), the cells of the bit tables
with the cups read off the configurations by `εCup`, and the offsets and pins at the sectors; the label data of the
printed templates at the tests and the copies are those of their codes, and at the comparisons up to the value, which
is that of the signed relaxed cups when the states of the rotations are supported on the sectors read off the cups
(`hES`). -/
def cutQTablesOfC
    (hRcode : ∀ (G : NonemptyConnectedPublicGraphInput) (a b : Fin (tagCount (PEx G)) → Fin D) (x : J₀),
      AtomForm (inp := fun ow : {o // Good o} × ZMod 4 => qInpQ PRo ow.1.1) (out := fun ow => qOutQ PRo ow.1.1) par
        (sOf PRo)
        (fun ow => ∑ τ, qWeight (sqrtNegOne R.f) ow.2 τ •
          qM₀CE PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit) R.σ (sOf PRo)
            (fun t pa => qM₀TableK (C.Q.W₀ C.crd) R.L.complexEmbedding (SqG G t) pa.1)
            (fun y l m g τ => qRelM₀ε PRo (sOf_dualL PRo) C.crd (K := R.L.K) rdS C.εS y l m g τ) a b x
            ⟨ow.1.1, IdxC a b x ow.1.1⟩ τ)
        (qAtomProg (fun o : {o // Good o} => qAtomQC qT o.1)
          (instantiateRefL (tabOfProgramAt tabQ (Fintype.equivFin J₀ x)) (List.ofFn a, List.ofFn b)) codeLetter Tab))
    (hES : ∀ (G : NonemptyConnectedPublicGraphInput) j
      (g : Group Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀)),
      (PGr G)[j]? = some g →
      ∀ (l r : List (CompiledLetter Lf.period))
      (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
        ((l ++ g.role.input ++ r).map (PRo).letter)),
      buildLayers PRo [.even] (((PGr G).take j).flatMap (Group.layers (PRo).words)) =
        some ⟨l ++ g.role.input ++ r, eb⟩ →
      l.length = g.posOf → ∀ (a b : Fin (tagCount (PEx G)) → Fin D) (x : J₀),
      QCmpSecSupp PRo (physRoleOf T R) tagTr lineR (sOf_dualL PRo) C.Cq.μx C.spS C.crd C.εS (QBfG G)
        ((SQ).hsupp G) R.σ (cupSecC PRo εCup) a b x
        ((qLegXs (l ++ g.role.input ++ r) (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).take g.posOf)
        (((qLegXs (l ++ g.role.input ++ r)
          (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).drop g.posOf).take g.role.input.length)
        ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
        (castP rfl (congrArg (List.map (PRo).letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
          (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
            (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0))) :
    CutQTables T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR (SQ) where
  mq := m
  Rq := Rq
  codeLetter := codeLetter
  sdT := C.sd
  par := par
  Tab := Tab
  s := sOf PRo
  nb := NbC
  hs := hs
  hsdT := sOf_dualL PRo
  qT := qT
  tabQ := tabQ
  qCellF := cutQCellFC T R F Pp gg tagTr lineR C rS offK₀ uC εCup Q.εC
  offQ := cutQOffQC T R F Pp gg tagTr lineR C rS uC Q.εC
  pinQ := cutQPinQC T R tagTr lineR uC Q.εC
  χK := qChiK PRo (NbC)
  ιq := sqrtNegOne R.f
  hι := sqrtNegOne_sq hRI
  DtC G j g hj l r eb hb hl a b _ x :=
    { mat' := fun o => qMatUE PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit) (fun t pa => (QBfG G) t pa.1)
        (CupEC) R.σ a b x ⟨o, IdxC a b x o⟩
      hval := congrFun (congrFun (value_qCmpExpr_idxS PRo (physRoleOf T R) tagTr lineR (sOf_dualL PRo) C.Cq.μx C.spS
        C.crd rdS C.εS
        (QBfG G) ((SQ).hsupp G) ((SQ).hBflag G) R.σ
        (fun z => R.L.complexEmbedding.injective (by rw [hσc, hσc, star_star]))
        (E := fun _ => Unit) (fun t pa => (QBfG G) t pa.1) (fun _ _ => rfl) (fun _ _ => ()) (cupSecC PRo εCup)
        a b x _ _ _ _ (hES G j g hj l r eb hb hl a b x)) ()) ()
      data := LabC G a b x id rfl rfl
        (qCmpExpr PRo
          ((qLegXs (l ++ g.role.input ++ r) (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).take g.posOf)
          (((qLegXs (l ++ g.role.input ++ r)
            (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).drop g.posOf).take g.role.input.length)
          ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
          (castP rfl (congrArg (List.map (PRo).letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _)) (DEC G eb)))
        _ (fun _ => HEq.rfl)
        (fun o => codeGood_qCmpExpr PRo (sOf PRo) (sOf_dualL PRo) _ _ _ _ (fun a' ha' => by
          rw [atoms_castP] at ha'
          exact refsGood_inputsCover (refsGood_prefixExpr PRo (PGr G) j eb hb a' ha')) o.1 o.2)
        (atomForm_comapC (hRcode G a b x) fun aw : AtomsOf (qCmpExpr PRo
            ((qLegXs (l ++ g.role.input ++ r) (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).take g.posOf)
            (((qLegXs (l ++ g.role.input ++ r)
              (prefixStateL PRo (stdConfig (PRo).words) (PGr G) j).2.2.1).drop g.posOf).take g.role.input.length)
            ((l ++ g.role.input ++ r).drop (g.posOf + g.role.input.length))
            (castP rfl (congrArg (List.map (PRo).letter) (qLegXs_split (l ++ g.role.input ++ r) _ _ _))
              (DEC G eb))) × ZMod 4 =>
          (⟨aw.1.1, hGoodCmp _ _ _ _ aw.1.1 aw.1.2 (codeGood_qCmpExpr PRo (sOf PRo) (sOf_dualL PRo) _ _ _ _
            (fun a' ha' => by
            rw [atoms_castP] at ha'
            exact refsGood_inputsCover (refsGood_prefixExpr PRo (PGr G) j eb hb a' ha')) aw.1.1 aw.1.2)
            (sortReaders_qCmpExpr PRo (sOf PRo) (sOf_dualL PRo) _ _ _ _ (fun a' ha' => by
              rw [atoms_castP] at ha'
              exact readerSort_prefixExpr PRo (PGr G) (FIT G) j eb hb a' ha') aw.1.1 aw.1.2)⟩, aw.2))
        (fun o c tb htb => hHcode _ _ o.1 (hGoodCmp _ _ _ _ o.1 o.2
          (codeGood_qCmpExpr PRo (sOf PRo) (sOf_dualL PRo) _ _ _ _ (fun a' ha' => by
          rw [atoms_castP] at ha'
          exact refsGood_inputsCover (refsGood_prefixExpr PRo (PGr G) j eb hb a' ha')) o.1 o.2)
          (sortReaders_qCmpExpr PRo (sOf PRo) (sOf_dualL PRo) _ _ _ _ (fun a' ha' => by
            rw [atoms_castP] at ha'
            exact readerSort_prefixExpr PRo (PGr G) (FIT G) j eb hb a' ha') o.1 o.2)) c tb htb) }
  DtT G j w eb hb a x :=
    QLabelData.toV _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (LabC G a a x qTestOc (qTestOc_inp PRo) (qTestOc_out PRo)
        (.comp (PExpr.embedR (DEC G eb)) (PExpr.reflectR (DEC G eb))) _
        (fun c => (heq_qMatU_test PRo (physRoleOf T R) tagTr lineR (QBfG G) ((SQ).hsupp G) R.σ (QCupS) a x c).trans
          (heq_of_eq (by
            rcases c with c | c <;>
              exact (qMatUE_coupon PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit) (fun t pa => (QBfG G) t pa.1)
                (CupEC) R.σ (QBfG G) ((SQ).hsupp G) (fun _ _ => rfl) (QCupS) a a x _ _ _ _).symm)))
        (fun o => codeGood_testAtoms _ (refsGood_prefixExpr PRo (PGr G) (j + 1) eb hb) o.1 o.2)
        (atomForm_comapC (hRcode G a a x)
          fun aw : AtomsOf (PExpr.comp (PExpr.embedR (DEC G eb)) (PExpr.reflectR (DEC G eb))) × ZMod 4 =>
          (⟨qTestOc aw.1.1, by
          have hc := codeGood_testAtoms _ (refsGood_prefixExpr PRo (PGr G) (j + 1) eb hb) aw.1.1 aw.1.2
          have hs := sortReaders_testAtoms PRo _ (readerSort_prefixExpr PRo (PGr G) (FIT G) (j + 1) eb hb) aw.1.1 aw.1.2
          revert hc hs
          rcases aw.1.1 with c | c <;> exact hGoodK _ _ _⟩, aw.2))
        (fun o c tb htb => hHcode _ _ (qTestOc o.1) (by
          have hc := codeGood_testAtoms _ (refsGood_prefixExpr PRo (PGr G) (j + 1) eb hb) o.1 o.2
          have hs := sortReaders_testAtoms PRo _ (readerSort_prefixExpr PRo (PGr G) (FIT G) (j + 1) eb hb) o.1 o.2
          revert hc hs
          rcases o.1 with c | c <;> exact hGoodK _ _ _) c tb htb))
  DtL G eb hb a b x :=
    QLabelData.toV _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (LabC G a b x qCopyOc (qCopyOc_inp PRo) (qCopyOc_out PRo)
        (.comp (PExpr.embedR (PExpr.copyAt true (DEC G eb)))
          (PExpr.reflectR (PExpr.copyAt false (DEC G eb)))) _
        (fun c => (heq_qMatU_copy PRo (physRoleOf T R) tagTr lineR (QBfG G) ((SQ).hsupp G) R.σ (QCupS)
          ((SQ).hBflag G) a b x c).trans
          (heq_of_eq (by
            rcases c with ⟨fl, c⟩ | ⟨fl, c⟩ <;>
              exact (qMatUE_coupon PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit) (fun t pa => (QBfG G) t pa.1)
                (CupEC) R.σ (QBfG G) ((SQ).hsupp G) (fun _ _ => rfl) (QCupS) a b x _ _ _ _).symm)))
        (fun o => codeGood_copyAtoms _ (refsGood_prefixExpr PRo (PGr G) (PGr G).length eb
          (by rw [List.take_length]; exact hb)) o.1 o.2)
        (atomForm_comapC (hRcode G a b x)
          fun aw : AtomsOf (PExpr.comp (PExpr.embedR (PExpr.copyAt true (DEC G eb)))
            (PExpr.reflectR (PExpr.copyAt false (DEC G eb)))) × ZMod 4 =>
          (⟨qCopyOc aw.1.1, by
          have hc := codeGood_copyAtoms _ (refsGood_prefixExpr PRo (PGr G) (PGr G).length eb
            (by rw [List.take_length]; exact hb)) aw.1.1 aw.1.2
          have hs := sortReaders_copyAtoms PRo _ (readerSort_prefixExpr PRo (PGr G) (FIT G) (PGr G).length eb
            (by rw [List.take_length]; exact hb)) aw.1.1 aw.1.2
          revert hc hs
          rcases aw.1.1 with c | c <;> exact hGoodK _ _ _⟩, aw.2))
        (fun o c tb htb => hHcode _ _ (qCopyOc o.1) (by
          have hc := codeGood_copyAtoms _ (refsGood_prefixExpr PRo (PGr G) (PGr G).length eb
            (by rw [List.take_length]; exact hb)) o.1 o.2
          have hs := sortReaders_copyAtoms PRo _ (readerSort_prefixExpr PRo (PGr G) (FIT G) (PGr G).length eb
            (by rw [List.take_length]; exact hb)) o.1 o.2
          revert hc hs
          rcases o.1 with c | c <;> exact hGoodK _ _ _) c tb htb))
  DtTL G eb hb a x :=
    QLabelData.toV _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (LabC G a a x (fun c => (false, qLiftAtom c)) (qLiftOc_inp PRo) (qLiftOc_out PRo) (DEC G eb) _
        (fun c => (heq_qMatU_lift PRo (physRoleOf T R) tagTr lineR (QBfG G) ((SQ).hsupp G) R.σ (QCupS) a x c).trans
          (heq_of_eq (qMatUE_coupon PRo (physRoleOf T R) tagTr lineR (E := fun _ => Unit)
            (fun t pa => (QBfG G) t pa.1) (CupEC) R.σ (QBfG G) ((SQ).hsupp G) (fun _ _ => rfl) (QCupS) a a x _ _ _
            _).symm))
        (fun o => codeGood_liftAtoms _ (refsGood_prefixExpr PRo (PGr G) (PGr G).length eb
          (by rw [List.take_length]; exact hb)) o.1 o.2)
        (by
          have h := atomForm_comapC (hRcode G a a x)
            (fun aw : AtomsOf (decorateL (compiledRefsL PRo (stdConfig (PRo).words) (PGr G))
                (compiledReaderRefsL PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0) × ZMod 4 =>
              ((⟨(false, qLiftAtom aw.1.1), hGoodK _ _ _ (codeGood_liftAtoms _
                (refsGood_prefixExpr PRo (PGr G) (PGr G).length eb (by rw [List.take_length]; exact hb))
                aw.1.1 aw.1.2) (sortReaders_liftAtoms PRo _ (readerSort_prefixExpr PRo (PGr G) (FIT G)
                  (PGr G).length eb (by rw [List.take_length]; exact hb)) aw.1.1 aw.1.2)⟩ : {o // Good o}), aw.2))
          exact h)
        (fun o c tb htb => hHcode _ _ (false, qLiftAtom o.1) (hGoodK _ _ _ (codeGood_liftAtoms _
          (refsGood_prefixExpr PRo (PGr G) (PGr G).length eb (by rw [List.take_length]; exact hb)) o.1 o.2)
          (sortReaders_liftAtoms PRo _ (readerSort_prefixExpr PRo (PGr G) (FIT G) (PGr G).length eb
            (by rw [List.take_length]; exact hb)) o.1 o.2)) c tb htb))


end CutQTablesC

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
