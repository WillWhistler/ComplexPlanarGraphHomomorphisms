module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQLive
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBfQAtoms
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The bit split of type Q of the fibre family from the port laws of the atoms

See Lemma 17.27.

On the live coordinates of coordinates of type Q of the gauged fibre, with signs of the sectors `sec`, the generator
carrying them `rS`, two bits on `A`, the typed `X` and its dual and one on the lines, the restricted family satisfying
the port laws of the atoms (`hX`) with the parities of its bit blocks given by the coupons (`hpar`) has the bit split
with phase bit parts (`qSqAtoms`). When the family vanishes off the tuples of live letters, its fibre blocks vanish off
the fibre law at common end labels, its maps and the edge bits read the tags through the configuration of their
references and depend only on the tags at their positions, and `i` and its entries lie in the range of the embedding,
this split is a bit split of type Q of the fibre family (`cutQSplitOfPhase`), with the phase bit parts of the atoms
(`cutQSplitOfPhase_Bt`); the edge and line bits `uEt` are read at the outer labels (Section 17).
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

section CutQSplitPhase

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

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PRo Notation.PEx
  SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFam

variable (LB : LetterBends PRo F (physLetterT T R))
  {Gl : Type} [CommGroup Gl] [DecidableEq Gl] (tagTr : Fin D → Gl) [MulAction Gl J₀]
  (lineR : LineLetter Lf.period → Equiv.Perm J₀)

attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz

variable {LB} (C : CutQCoords T R F Pp gg LB (D := D))

open scoped Notation.PSig_2 SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PFL

/-- A fibre block of the family on the live coordinates is a restriction of its fibre block on all coordinates. -/
theorem fibreBlkK_liveFam_eq_zero (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtom PSig) (p : Path J₀ ((PSig).input a.1)) (q : Path J₀ ((PSig).output a.1))
    (h : fibreBlkK (fullCoords PΦ PL) (PFam G t) a p q = 0) :
    fibreBlkK (liveCoords (fullCoords PΦ PL) C.live) (PFL G t) a p q = 0 := by
  ext j i
  rw [← fibreBlkK_live (fullCoords PΦ PL) C.live (PFam G t) a p q j i, h]
  rfl

variable (sec : ∀ x, Fin (C.Cq.dim₀ x) → Fin 2) (rS : Fin (physTables T R).letters → Bool)
  (hμ : ∀ x, C.Cq.μx x = 1 ∨ C.Cq.μx x = 2) (hA : C.Cq.μx ((PRo).letter .even) = 2)
  (hXo : ∀ o, C.Cq.μx ((PRo).letter (.odd o)) = 2) (hL : ∀ r b, C.Cq.μx ((PRo).letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX PRo x → sec x t = 0)
  (offK : NonemptyConnectedPublicGraphInput → Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin D) → RefAtom PSig → J₀ → J₀ →
    Fin 2 × Fin 2)

variable (hX : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀),
    ∀ r ∈ atomRels PRo (physRoleOf T R) (fun a' => uEt G t a' b c) a, KHolds C.Cq sec rS ((PFL G t) a b c) r)

variable (hpar : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀)
    (j : WordIdx C.Cq.dim₀ ((PSig).output a.1)) (i : WordIdx C.Cq.dim₀ ((PSig).input a.1))
    (y : WordIdx C.Cq.μx ((PSig).output a.1) × WordIdx C.Cq.μx ((PSig).input a.1)),
    bitBlk C.Cq.sp ((PFL G t) a b c) j i y.1 y.2 ≠ 0 →
      bitSum ((PSig).output a.1) ((PSig).input a.1) y = offK G a.1 b c)

variable (hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀) (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
    (¬ AllLive (fullCoords PΦ PL) C.live ((PSig).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) C.live ((PSig).input a.1) i) → (PFam G t) a b c j i = 0)

variable (hfib : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (p : Path J₀ ((PSig).input a.1)) (q : Path J₀ ((PSig).output a.1)),
    q 0 = p 0 → q (Fin.last _) = p (Fin.last _) →
    fibreLawP lineR (tagSteps tagTr) PRo (physRoleOf T R) (List.ofFn t, List.ofFn t) a p ≠ some q →
    fibreBlkK (fullCoords PΦ PL) (PFam G t) a p q = 0)

variable (hΨc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) c (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      (PFam G t) (c, r) = (PFam G t) (c, r'))

variable (huc : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) c (r r' : TagRefs),
    refConfig (List.ofFn t, List.ofFn t) r = refConfig (List.ofFn t, List.ofFn t) r' →
      ∀ b d, uEt G t (c, r) b d = uEt G t (c, r') b d)

variable (hΨp : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      (PFam G z) (forgetL a) = (PFam G z') (forgetL a))

variable (hup : ∀ (G : NonemptyConnectedPublicGraphInput) (z z' : Fin (tagCount (PEx G)) → Fin D)
    (a : RefAtomL PSig (1 + 2 * Lf.period)),
    (∀ p ∈ refPos a, (List.ofFn z).getD p 0 = (List.ofFn z').getD p 0) →
      ∀ b d, uEt G z (forgetL a) b d = uEt G z' (forgetL a) b d)

variable (hIK : Complex.I ∈ RingHom.fieldRange R.L.complexEmbedding)

variable (hK : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
    (b c : J₀)
    (j : WordIdx (pdim PΦ PL) ((PSig).output a.1)) (i : WordIdx (pdim PΦ PL) ((PSig).input a.1)),
    (PFam G t) a b c j i ∈ R.L.complexEmbedding.range)

end CutQSplitPhase

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
