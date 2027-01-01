module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitPhase
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBfQAtomsC
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The bit split of type Q of the fibre family at the sectors read off the configurations

The coordinates restrict to the read projections; at the blocks of type Q, the sector `ε` of the tag of a
coordinate of `A` at its labels and the corner twists of `A`; the tags and labels, hence the sectors of the
legs of `A`, are fixed before the bits are summed (Lemmas 17.26 and 17.27).

On the live coordinates of coordinates of type Q of the gauged fibre, with signs `sec` of the sectors of the typed `X`
and sectors `secA` of the coordinates of `A`, the restricted family satisfying the port laws of the atoms at the summed
sectors (`hXT`), with the parities of its bit blocks given by the coupons (`hpar`) and the sector vectors of its
nonzero bit blocks read off the configurations and outer labels (`hεC`), has the bit split of the atoms at these
sector vectors (`qSplitAtomsC`). With the support, configuration and position laws of the family and the edge bits it
is a bit split of type Q of the fibre family (`cutQSplitOfPhaseC`), with the phase bit parts of the atoms at the
sectors (`cutQSplitOfPhaseC_Bt`).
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

section CutQSplitPhaseC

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

variable (sec : ∀ x, Fin (C.Cq.dim₀ x) → Fin 2) (rS : Fin (physTables T R).letters → Bool)
  (hμ : ∀ x, C.Cq.μx x = 1 ∨ C.Cq.μx x = 2) (hA : C.Cq.μx ((PRo).letter .even) = 2)
  (hXo : ∀ o, C.Cq.μx ((PRo).letter (.odd o)) = 2) (hL : ∀ r b, C.Cq.μx ((PRo).letter (.line r b)) = 1)
  (hsec0 : ∀ x t, ¬ QIsX PRo x → sec x t = 0)
  (offK : NonemptyConnectedPublicGraphInput → Fin (PSig).coupons → J₀ → J₀ → Fin 2)
  (uEt : ∀ G : NonemptyConnectedPublicGraphInput, (Fin (tagCount (PEx G)) → Fin D) → RefAtom PSig → J₀ → J₀ →
    Fin 2 × Fin 2)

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

set_option maxHeartbeats 520000 in
open Classical in
/-- **The bit split of type Q of the fibre family at the sectors read off the configurations**
(Lemmas 17.26 and 17.27): at every tuple of tags the bit split of the atoms of the family restricted
to the live coordinates at
the sector vectors `εC` of their configurations and outer labels (`qSplitAtomsC`); the family vanishes off the tuples
of live letters (`hlive`), its fibre blocks vanish off the fibre law at common end labels (`hfib`), its maps and edge
bits read the tags through the configuration of their references (`hΨc`, `huc`) and depend only on the tags at the
positions of the references (`hΨp`, `hup`), and `i` (`hIK`) and its entries (`hK`) lie in the range of the embedding. -/
def cutQSplitOfPhaseC
    (εC : ∀ k : Fin (PSig).coupons, Config D → J₀ → J₀ → SecAtom PRo (k, qNoRefs))
    (εOf : ∀ a : RefAtom PSig, WordIdx C.Cq.dim₀ ((PSig).output a.1) → WordIdx C.Cq.dim₀ ((PSig).input a.1) →
      SecAtom PRo a)
    (secA : ∀ x, Fin (C.Cq.dim₀ x) → Fin 2)
    (hsecA : ∀ (a : RefAtom PSig) (j : WordIdx C.Cq.dim₀ ((PSig).output a.1))
      (i : WordIdx C.Cq.dim₀ ((PSig).input a.1)),
      (∀ m, posSec secA ((PSig).output a.1) m j = tOε PRo a (εOf a j i) m) ∧
        ∀ m, posSec secA ((PSig).input a.1) m i = tIε PRo a (εOf a j i) m)
    (hXT : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
      (b c : J₀), ∀ r ∈ atomRels PRo (physRoleOf T R) (fun a' => uEt G t a' b c) a,
        KHolds C.Cq (fun x t => sec x t + secA x t) rS ((PFL G t) a b c) r)
    (hεC : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) (a : RefAtom PSig)
      (b c : J₀) (j : WordIdx C.Cq.dim₀ ((PSig).output a.1)) (i : WordIdx C.Cq.dim₀ ((PSig).input a.1)),
      bitBlk C.Cq.sp ((PFL G t) a b c) j i ≠ 0 →
        εOf a j i = εC a.1 (refConfig (List.ofFn t, List.ofFn t) a.2) b c) :
    CutQSplit T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e tagTr lineR C :=
  have hI : Complex.I ∈ R.L.complexEmbedding.range := RingHom.mem_range.mpr (RingHom.mem_fieldRange.mp hIK)
  { hlive := hlive
    Sq := fun G => qSplitAtomsC
      PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R) sec hsec0 (offK G) εC
        (fun _ => εOf) (fun t => PFL G t) (uEt G) secA (fun _ => hsecA) (hXT G) (hpar G) (hεC G)
    hcov := fun G t a b c τ j i => qSplitAtomsC_M₀_mem
      PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R) sec hsec0 (offK G) εC
        (fun _ => εOf) (fun t => PFL G t) (uEt G) secA (fun _ => hsecA) (hXT G) (hpar G) (hεC G)
      _ hI t (fun a b c o i => hK G t a b c _ _) a b c τ j i
    hcovB := fun G t a b c τ j i => qSplitAtomsC_Bt_mem
      PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R) sec hsec0 (offK G) εC
        (fun _ => εOf) (fun t => PFL G t) (uEt G) secA (fun _ => hsecA) (hXT G) (hpar G) (hεC G)
      _ hI t a b c τ j i
    hsupp := fun G => qBfQC_hsupp
      PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R) sec hsec0 (offK G) εC
        (fun _ => εOf) (fun t => PFL G t) (uEt G) secA (fun _ => hsecA) (hXT G) (hpar G) (hεC G)
      R.L.complexEmbedding C.spS (C.Q.W₀ C.crd) tagTr lineR
      fun t a p q h0 hl hlaw => fibreBlkK_liveFam_eq_zero T R F Pp gg C₀ O hO RQℓ hRQℓ RQ h_rq gR hgR hzero e C
        G t a p q (hfib G t a p q h0 hl hlaw)
    hBflag := fun G => qBfQC_hBflag
      PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R) sec hsec0 (offK G) εC
        (fun _ => εOf) (fun t => PFL G t) (uEt G) secA (fun _ => hsecA) (hXT G) (hpar G) (hεC G)
      R.L.complexEmbedding C.spS (C.Q.W₀ C.crd)
      (fun t c r r' h => by
        funext b d j i
        exact congrFun (congrFun (congrFun (congrFun (hΨc G t c r r' h) b) d) _) _)
      (huc G)
    hMo := fun G => qBfQC_hMo
      PRo rS C.Cq hμ hA hXo hL (physRoleOf T R) (physRoles_coupon_roleOf T R) sec hsec0 (offK G) εC
        (fun _ => εOf) (fun t => PFL G t) (uEt G) secA (fun _ => hsecA) (hXT G) (hpar G) (hεC G)
      R.L.complexEmbedding C.spS (C.Q.W₀ C.crd) (qBitEmbK C.Q.hμ C.spS)
      (fun z z' a h => by
        funext b d j i
        exact congrFun (congrFun (congrFun (congrFun (hΨp G z z' a h) b) d) _) _)
      (hup G) }

end CutQSplitPhaseC

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
