module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitPhase
public import SymPlGH.Evaluation.Ordinary.Record.Q.QDtXMats
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBitPhaseRoles
public import SymPlGH.Evaluation.Ordinary.Record.Q.QSecWords
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupSec
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The bit fields of the label data at the cut

Lemmas 17.26 and 17.27 (the blocks of type Q).

At the bit split with phase bit parts of the fibre family at the cut (`cutQSplitOfPhase`), with the coupon parities
and the edge bits read at the configuration of the references (`hoffK`, `huC`), the cells of the bit tables, of the
offsets and of the pins (`cutQCellF`, `cutQOffQ`, `cutQPinQ`) carry the hypotheses of the bit fields of the label
data: the bit tables of the split have the forms of the phase cells, the cups of the letters those of the zero cells,
the matrix parts their sectors at the offsets of the atoms and their fixed twists (`cutQ_hBs`, `cutQ_hcupB`,
`cutQ_hM₀sec`, `cutQ_hcupsec`, `cutQ_hM₀pin`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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

section CutQDtX

without_info_trees
open scoped Notation.PΦ

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q

without_info_trees
open scoped Notation.PRo

without_info_trees
open scoped Notation.PEx

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam

without_info_trees
open scoped Notation.PSig_2

without_info_trees
open scoped SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFL

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "SqG" G:max t:max =>
  (qSqAtoms PRo (physRoleOf T R) (fun t => PFL G t) sec rS (physRoles_coupon_roleOf T R) hμ hA hXo hL hsec0
    (offK G) (uEt G) (hX G) (hpar G) t)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "QBfG" G:max =>
  (qBfQ PRo R.L.complexEmbedding C.spS (C.Q.W₀ C.crd) (fun t => SqG G t))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "QCupC" =>
  (qRelCup PRo (sOf_dualL PRo) C.spS C.crd (K := R.L.K))

without_info_trees
variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

without_info_trees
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
  (LB : LetterBends PRo F (physLetterT T R))
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

without_info_trees
variable {LB} (C : CutQCoords T R F Pp gg LB (D := D))
  (sec : ∀ x, Fin (C.Cq.dim₀ x) → Fin 2) (rS : Fin (physTables T R).letters → Bool)
  (hμ : ∀ x, C.Cq.μx x = 1 ∨ C.Cq.μx x = 2) (hA : C.Cq.μx ((PRo).letter .even) = 2)
  (hXo : ∀ o, C.Cq.μx ((PRo).letter (.odd o)) = 2) (hL : ∀ r b, C.Cq.μx ((PRo).letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX PRo x → sec x t = 0)
  (offK : NonemptyConnectedPublicGraphInput → Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin D) → RefAtom PSig → J₀ → J₀ →
    Fin 2 × Fin 2)
  (hX : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀),
    ∀ r ∈ atomRels PRo (physRoleOf T R) (fun a' => uEt G t a' b c) a, KHolds C.Cq sec rS ((PFL G t) a b c) r)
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
  (offK₀ : Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (hoffK : ∀ G, offK G = offK₀)
  (uC : Fin (PSig).coupons → Config D → J₀ → J₀ → Fin 2 × Fin 2)
  (huC : ∀ G t (a : RefAtom PSig) b d, uEt G t a b d = uC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b d)

/-- The bits of the letters: one at two bit coordinates, none at one. -/
abbrev cutQNb (x : Fin (physTables T R).letters) : ℕ := if C.Cq.μx x = 2 then 1 else 0

/-- The bit coordinates of the letters. -/
abbrev cutQBx (x : Fin (physTables T R).letters) : Fin (C.Cq.μx x) ≃ (Fin (cutQNb T R F Pp gg C x) → ZMod 2) :=
  qBx (C.Cq.μx x) (cutQNb T R F Pp gg C x) (hμ x) rfl

variable (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I)

/-- The bit fields of the label data at the cut are the parities of the multiplicity indices. -/
theorem cutQ_hbxv (x : Fin (physTables T R).letters) (t : Fin (C.Cq.μx x)) (k : Fin (cutQNb T R F Pp gg C x)) :
    cutQBx T R F Pp gg C hμ x t k = fin2 t.val := by
  show ((t.val : ℕ) : ZMod 2) = fin2 t.val
  apply Fin.ext
  simp [fin2]
  rfl

variable (rdS : ∀ y, Fin (C.sd ^ sOf PRo y) → Fin 2)
  (hW : ∀ x l l' c t, C.Q.W₀ C.crd x l l' c t ≠ 0 → rdS x c = sec x t)

variable (hdual : ∀ x c, rdS ((PRo).letter (CompiledLetter.dualL x)) (relPartner PRo (sOf_dualL PRo) C.crd x c) =
    rdS ((PRo).letter x) c)
  (h0 : ∀ y c, ¬ QIsX PRo y → rdS y c = 0)
  (hσc : ∀ z, R.L.complexEmbedding (R.σ z) = star (R.L.complexEmbedding z))

end CutQDtX

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
