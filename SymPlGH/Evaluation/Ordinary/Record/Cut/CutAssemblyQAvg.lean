module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCapLinksQ
public import SymPlGH.Evaluation.Ordinary.Record.PhysAvgConds
public import SymPlGH.Evaluation.Ordinary.Record.PhysGaugeConds
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupFramesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTablesProj
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QFramesSum
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QFramesSumW
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The physical record of type Q as the average of the closed values of the blocks of type Q

See Lemmas 17.27 and 17.19.

Let the fibre of a record have bit coordinates of type Q on its live coordinates (`QCoordsK` on `liveCoords`), with
grades and index tuples of the matrix parts and of every coordinate of the fibre (`QTuplesF`), and let the fibre family
of the atoms vanish off the tuples of live letters, with a bit split `Sq` of its restriction to the live coordinates at
every tuple of tags. For the physical record tables, let the fibre be a plain palette in a gauge, with a code and the
configured data with code legs `physKindG` of the readers, the controlled projectors and the grade controlled
projectors. Then:

* the positions of the code legs of the atoms of the compiled expression are below the number of tags
  (`physKindG_idx_lt`);
* the closed values of the padded blocks of type Q (`qBfQ`, given by the tables of the matrix and bit parts of a bit
  split) are, over the complex embedding, those of the compiled expression at the fibre family at the points of the
  tags (`map_lvalB_qBfQ_closed`, from the frames `qAtomFramesLive` in the graded frames of the whole fibre and
  `map_lvalB_closed_relL`), and a record that is their average is a scaled fibre reading (`qBfQ_record_mem`); at the
  physical tables, `map_lvalB_physQ`; with the pure cups the frames of the bent atoms (`qBentFramesLive`);
* when the restriction of the family of every atom to the live coordinates is the sum of the families of its indexed
  atoms, each with a bit split, the same holds at the sums of the blocks of the indexed atoms (`qBfSum`):
  `qAtomFramesLiveSum`, `qBentFramesLiveSum`, `map_lvalB_qBfSum_closed`, `qBfSum_record_mem`; the frames at one
  index are those of the blocks `qBfQ`;
* the record of the fibre tables is the average over the exterior labels of these closed values
  (`physQ_tupleTagged_avg`): the record of the fibre tables is the average of the labelled values of the fibre family
  of the atoms (`recTupleTagged_compiledExpr`), which the reader projectors of the tags and the grade projectors keep
  (`absorb_cfgFamily_atoms`, with `phys_h_leg_g`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

namespace Ribbon

section ClosedSum

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] (κ : L.K →+* ℂ) (e : Fin D ≃ Fin Dp)
  (σ : L.K →+* L.K) (hκσ : ∀ z, κ (σ z) = star (κ z))
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]
  {Cq : QCoordsK (liveCoords (fullCoords Φ (someL σ')) live)} {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {k : ℕ}
  (Q : QTuplesF Cq Gq k (sOf ρ)) {sd : ℕ} [NeZero sd] (crd : Gq × Fin k ↪ Fin sd)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin (Cq.μx x)) {kt : ℕ}
  (legs : RefAtom (withReaders Tb.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
  (Ψ : ∀ a : RefAtom (withReaders Tb.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders Tb.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders Tb.signature).input a.1)) b c) ℂ)
  (Gm : ∀ a : RefAtom (withReaders Tb.signature), Mat F.dim (ofList (someL σ') ((withReaders Tb.signature).input a.1))
    (.tensor (ofList (someL σ') ((withReaders Tb.signature).output a.1)) (kWord (legs a))))
  (G_real : ∀ a, RReal (Gm a)) (dec : ∀ a, LegDecomp Cf (Gm a) (G_real a).mem (Ψ a))
  (hlive : ∀ t : Fin kt → Fin D, ∀ (a : RefAtom (withReaders Tb.signature)) (b c : J₀) j i,
    (¬ AllLive (fullCoords Φ (someL σ')) live ((withReaders Tb.signature).output a.1) j ∨
      ¬ AllLive (fullCoords Φ (someL σ')) live ((withReaders Tb.signature).input a.1) i) →
      kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
        (out := fun a => (withReaders Tb.signature).output a.1) (fun a => Ψ a (tagPointAt ι e t (idx a))) a b c j i = 0)
  {E : RefAtom (withReaders Tb.signature) → Type} [∀ a, Fintype (E a)]
  (ΨE : (Fin kt → Fin D) → ∀ (p : Σ a, E a) (_ _ : J₀),
    Matrix (WordIdx (liveCoords (fullCoords Φ (someL σ')) live).dim ((withReaders Tb.signature).output p.1.1))
      (WordIdx (liveCoords (fullCoords Φ (someL σ')) live).dim ((withReaders Tb.signature).input p.1.1)) ℂ)
  (hsumE : ∀ t a (b c : J₀), ∑ ε, ΨE t ⟨a, ε⟩ b c = liveFam (fullCoords Φ (someL σ')) live
    (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
      (out := fun a => (withReaders Tb.signature).output a.1) (fun a => Ψ a (tagPointAt ι e t (idx a)))) a b c)
  (Sq : ∀ t : Fin kt → Fin D, QSplitK (liveCoords (fullCoords Φ (someL σ')) live)
    (inp := fun p : Σ a, E a => (withReaders Tb.signature).input p.1.1)
    (out := fun p => (withReaders Tb.signature).output p.1.1) (ΨE t) Cq)
  (hcov : ∀ t p (b c : J₀) τ j i, (Sq t).M₀ p b c τ j i ∈ κ.range)
  (hcovB : ∀ t p (b c : J₀) τ j i, (Sq t).Bt p b c τ j i ∈ κ.range)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

/-- **The summed blocks of type Q of the atoms of the compiled roles** (`qBfSum` on the atoms with readers). -/
abbrev qBfSumQ (W₀ : ∀ x (_ _ : J₀), Matrix (Fin (sd ^ sOf ρ x)) (Fin (Cq.dim₀ x)) ℂ) (t : Fin kt → Fin D) :
    ∀ a : RefAtom (withReaders Tb.signature), Path J₀ ((withReaders Tb.signature).input a.1) →
      Path J₀ ((withReaders Tb.signature).output a.1) →
      Matrix (WordIdx dQ ((withReaders Tb.signature).output a.1)) (WordIdx dQ ((withReaders Tb.signature).input a.1))
        L.K :=
  qBfSum (inp := fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
    (out := fun a => (withReaders Tb.signature).output a.1) (C := Cq) (ΨE := ΨE) κ spS W₀ Sq t

include hκσ hlive hsumE hcov hcovB in
/-- **Labelled frames with reflections of the padded summed blocks of type Q in the graded frames of the whole fibre**
(Theorem 17.23, restriction to the read projections; Lemma 17.27, contraction at fixed tags):
`QTuplesF.atomFramesFSum` at
the tables of the matrix and bit parts of the bit splits of the indexed atoms. -/
def qAtomFramesLiveSum (S₀ : Set (RefAtom (withReaders Tb.signature))) (idx_lt : ∀ a ∈ S₀, ∀ i, idx a i < kt) :
    AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sd := sd * 2) (sOf ρ) σ S₀ kt
      (fun t => padBlk (qBitEmbK Q.hμ spS) (qBfSumQ ρ κ spS ΨE Sq (Q.W₀ crd) t)) (Q.Wfull crd) :=
  Q.atomFramesFSum Cf (L.toMatrixValuePresentation D) κ e σ hκσ crd spS S₀ kt legs idx idx_lt Ψ Gm G_real dec hlive
    ΨE Sq hsumE (fun t => qM₀TableK (Q.W₀ crd) κ (Sq t)) (fun t => qBitTableK κ (Sq t))
    (fun t pa _ p q _ τ => qBitTableK_map (Sq t) (hcovB t) pa p q τ)
    (fun t pa _ p q _ τ => qM₀TableK_rel (Q.W₀ crd) (Q.W₀_conj_mul crd) (Q.W₀_zeroOne crd) (Sq t) (hcov t) pa p q τ)
    (fun t pa _ p q _ τ => qM₀TableK_relR (Q.W₀ crd) (Q.W₀_conj_mul crd) (Q.W₀_zeroOne crd) (Sq t) (hcov t) pa p q τ)
    (fun t pa _ p q _ τ => qM₀TableK_proj (Q.W₀ crd) (Q.W₀_conj_mul crd) (Q.W₀_zeroOne crd) (Sq t) (hcov t) pa p q τ)
    (fun t pa _ p q _ τ => qM₀TableK_projR (Q.W₀ crd) (Q.W₀_conj_mul crd) (Q.W₀_zeroOne crd) (Sq t) (hcov t) pa p q τ)

include hκσ hlive hsumE hcov hcovB in
/-- **Labelled frames with reflections of the padded summed blocks and the pure cups of type Q in the graded frames of
the whole fibre** (Lemma 17.27): `QTuplesF.capFramesFSumW` at the tables of the matrix and bit parts of the bit
splits of the indexed atoms, for pure cups signed by the weights `wc` of the coordinates of their letter legs in the
form of the graded frames (`hform`). -/
def qBentFramesLiveSum (LB : LetterBends ρ F σ')
    (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
    (wc : ∀ x : CompiledLetter N, Fin (pdim Φ (someL σ') (ρ.letter x)) → (L.toMatrixValuePresentation D).K)
    (hform : PureCupFormLW ρ Φ σ' LB (P := L.toMatrixValuePresentation D) κ (sOf ρ) hsd (qCrd crd) Q.frames
      (Q.tupWQ ρ crd wc))
    (S₀ : Set (RefAtom (withReaders Tb.signature))) (idx_lt : ∀ a ∈ S₀, ∀ i, idx a i < kt) :
    AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sd := sd * 2) (sOf ρ) σ
      (inp := Sum.elim (fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
        fun _ : CompiledLetter N => ([] : List (Fin Tb.letters)))
      (out := Sum.elim (fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).output a.1)
        fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) (sumSet S₀ Set.univ) kt
      (fun t => sumMatL (padBlk (qBitEmbK Q.hμ spS) (qBfSumQ ρ κ spS ΨE Sq (Q.W₀ crd) t))
        (fun x p q => pureCupMatLW ρ (sOf ρ) hsd Q.SpF (qCrd crd) (Q.tupWQ ρ crd wc) x (p 0) (q 1))) (Q.Wfull crd) :=
  Q.capFramesFSumW (P := L.toMatrixValuePresentation D) ρ Cf LB κ e hsd crd wc σ hκσ hκσ hform spS S₀ kt legs idx
    idx_lt
    Ψ Gm G_real dec hlive ΨE Sq hsumE (fun t => qM₀TableK (Q.W₀ crd) κ (Sq t)) (fun t => qBitTableK κ (Sq t))
    (fun t pa _ p q _ τ => qBitTableK_map (Sq t) (hcovB t) pa p q τ)
    (fun t pa _ p q _ τ => qM₀TableK_rel (Q.W₀ crd) (Q.W₀_conj_mul crd) (Q.W₀_zeroOne crd) (Sq t) (hcov t) pa p q τ)
    (fun t pa _ p q _ τ => qM₀TableK_relR (Q.W₀ crd) (Q.W₀_conj_mul crd) (Q.W₀_zeroOne crd) (Sq t) (hcov t) pa p q τ)
    (fun t pa _ p q _ τ => qM₀TableK_proj (Q.W₀ crd) (Q.W₀_conj_mul crd) (Q.W₀_zeroOne crd) (Sq t) (hcov t) pa p q τ)
    (fun t pa _ p q _ τ => qM₀TableK_projR (Q.W₀ crd) (Q.W₀_conj_mul crd) (Q.W₀_zeroOne crd) (Sq t) (hcov t) pa p q τ)

end ClosedSum

section Closed

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables L}
  (ρ : CompiledRoles Tb N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {Dp : ℕ} (Cf : CodeFibre Φ Dp)
  {σ' : Fin Tb.letters → ι} {D : ℕ} [NeZero D] (κ : L.K →+* ℂ) (e : Fin D ≃ Fin Dp)
  (σ : L.K →+* L.K) (hκσ : ∀ z, κ (σ z) = star (κ z))
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]
  {Cq : QCoordsK (liveCoords (fullCoords Φ (someL σ')) live)} {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {k : ℕ}
  (Q : QTuplesF Cq Gq k (sOf ρ)) {sd : ℕ} [NeZero sd] (crd : Gq × Fin k ↪ Fin sd)
  {dQ : Fin Tb.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin (Cq.μx x)) {kt : ℕ}
  (legs : RefAtom (withReaders Tb.signature) → ℕ) (idx : ∀ a, Fin (legs a) → ℕ)
  (Ψ : ∀ a : RefAtom (withReaders Tb.signature), PIdx Dp (kWord (ι := ι) (legs a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') ((withReaders Tb.signature).output a.1)) b c)
      (Φ.Idx (ofList (someL σ') ((withReaders Tb.signature).input a.1)) b c) ℂ)
  (Gm : ∀ a : RefAtom (withReaders Tb.signature), Mat F.dim (ofList (someL σ') ((withReaders Tb.signature).input a.1))
    (.tensor (ofList (someL σ') ((withReaders Tb.signature).output a.1)) (kWord (legs a))))
  (G_real : ∀ a, RReal (Gm a)) (dec : ∀ a, LegDecomp Cf (Gm a) (G_real a).mem (Ψ a))
  (hlive : ∀ t : Fin kt → Fin D, ∀ (a : RefAtom (withReaders Tb.signature)) (b c : J₀) j i,
    (¬ AllLive (fullCoords Φ (someL σ')) live ((withReaders Tb.signature).output a.1) j ∨
      ¬ AllLive (fullCoords Φ (someL σ')) live ((withReaders Tb.signature).input a.1) i) →
      kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
        (out := fun a => (withReaders Tb.signature).output a.1) (fun a => Ψ a (tagPointAt ι e t (idx a))) a b c j i = 0)
  (Sq : ∀ t : Fin kt → Fin D, QSplitK (liveCoords (fullCoords Φ (someL σ')) live)
    (liveFam (fullCoords Φ (someL σ')) live
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
        (out := fun a => (withReaders Tb.signature).output a.1) (fun a => Ψ a (tagPointAt ι e t (idx a))))) Cq)
  (hcov : ∀ t a (b c : J₀) τ j i, (Sq t).M₀ a b c τ j i ∈ κ.range)
  (hcovB : ∀ t a (b c : J₀) τ j i, (Sq t).Bt a b c τ j i ∈ κ.range)

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

include hκσ hlive hcov hcovB in
/-- **Labelled frames with reflections of the padded blocks of type Q in the graded frames of the whole fibre**
(Theorem 17.23, restriction to the read projections; Lemma 17.27): `qAtomFramesLiveSum` at one index. -/
def qAtomFramesLive (S₀ : Set (RefAtom (withReaders Tb.signature))) (idx_lt : ∀ a ∈ S₀, ∀ i, idx a i < kt) :
    AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sd := sd * 2) (sOf ρ) σ S₀ kt
      (fun t => padBlk (qBitEmbK Q.hμ spS) (qBfQ ρ κ spS (Q.W₀ crd) Sq t)) (Q.Wfull crd) :=
  (qAtomFramesLiveSum ρ Cf κ e σ hκσ Q crd spS legs idx Ψ Gm G_real dec hlive
    (fun t pa => liveFam (fullCoords Φ (someL σ')) live
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
        (out := fun a => (withReaders Tb.signature).output a.1) (fun a => Ψ a (tagPointAt ι e t (idx a)))) pa.1)
    (fun _ _ _ _ => Fintype.sum_unique _) (fun t => qSplitUnit (Sq t)) (fun t pa => hcov t pa.1)
    (fun t pa => hcovB t pa.1) S₀ idx_lt).congrM fun t a _ =>
      congrArg (fun B => padBlk (qBitEmbK Q.hμ spS) B a) (qBfSum_unit κ spS (Q.W₀ crd) Sq t)

include hκσ hlive hcov hcovB in
/-- **Labelled frames with reflections of the padded blocks and the pure cups of type Q in the graded frames of the
whole fibre** (Lemma 17.27): `qBentFramesLiveSum` at one index. -/
def qBentFramesLive (LB : LetterBends ρ F σ')
    (hsd : ∀ y, sOf ρ (ρ.letter (CompiledLetter.dualL y)) = sOf ρ (ρ.letter y))
    (wc : ∀ x : CompiledLetter N, Fin (pdim Φ (someL σ') (ρ.letter x)) → (L.toMatrixValuePresentation D).K)
    (hform : PureCupFormLW ρ Φ σ' LB (P := L.toMatrixValuePresentation D) κ (sOf ρ) hsd (qCrd crd) Q.frames
      (Q.tupWQ ρ crd wc))
    (S₀ : Set (RefAtom (withReaders Tb.signature))) (idx_lt : ∀ a ∈ S₀, ∀ i, idx a i < kt) :
    AtomFramesL Φ Cf σ' (L.toMatrixValuePresentation D) κ e (sd := sd * 2) (sOf ρ) σ
      (inp := Sum.elim (fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
        fun _ : CompiledLetter N => ([] : List (Fin Tb.letters)))
      (out := Sum.elim (fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).output a.1)
        fun y => [ρ.letter (CompiledLetter.dualL y), ρ.letter y]) (sumSet S₀ Set.univ) kt
      (fun t => sumMatL (padBlk (qBitEmbK Q.hμ spS) (qBfQ ρ κ spS (Q.W₀ crd) Sq t))
        (fun x p q => pureCupMatLW ρ (sOf ρ) hsd Q.SpF (qCrd crd) (Q.tupWQ ρ crd wc) x (p 0) (q 1))) (Q.Wfull crd) :=
  (qBentFramesLiveSum ρ Cf κ e σ hκσ Q crd spS legs idx Ψ Gm G_real dec hlive
    (fun t pa => liveFam (fullCoords Φ (someL σ')) live
      (kronFam Φ (someL σ') (inp := fun a : RefAtom (withReaders Tb.signature) => (withReaders Tb.signature).input a.1)
        (out := fun a => (withReaders Tb.signature).output a.1) (fun a => Ψ a (tagPointAt ι e t (idx a)))) pa.1)
    (fun _ _ _ _ => Fintype.sum_unique _) (fun t => qSplitUnit (Sq t)) (fun t pa => hcov t pa.1)
    (fun t pa => hcovB t pa.1) LB hsd wc hform S₀ idx_lt).congrM fun t x _ => by
      rcases x with a | y
      · exact congrArg (fun B => padBlk (qBitEmbK Q.hμ spS) B a) (qBfSum_unit κ spS (Q.W₀ crd) Sq t)
      · rfl

include hκσ G_real dec hlive hcov hcovB in
/-- **The closed values of the padded blocks of type Q are those of the fibre family at the points of the tags**
(Theorem 17.23 and Lemma 17.27: the same frames on the two ends of a matched wire): when the layers of the groups
build the closed
expression `eb` and its atoms carry code legs below the number of tags, at every exterior label the labelled value of
the decorated prefix state at the padded blocks of type Q (`qBfQ`) is, over the complex embedding, the labelled
value of
the compiled expression at the fibre family at the points of the tags (the frames `qAtomFramesLive`,
`map_lvalB_closed_relL`). -/
theorem map_lvalB_qBfQ_closed (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (idx_lt : ∀ a ∈ {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups}, ∀ i, idx a i < kt)
    (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter) (([] : List (CompiledLetter N)).map ρ.letter))
    (hb : buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩)
    (t : Fin kt → Fin D) (x : J₀) :
    κ (lvalB (padBlk (qBitEmbK Q.hμ spS) (qBfQ ρ κ spS (Q.W₀ crd) Sq t))
        (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0) (atLabel x, ()) (atLabel x, ())) =
      lvalB (fibreBlkΨ Φ (someL σ') fun a => Ψ a (tagPointAt ι e t (idx a)))
        (compiledRefExpr ρ (stdConfig ρ.words) groups) (atLabel x, ()) (atLabel x, ()) := by
  rw [compiledRefExpr, compiledExpr_eq_prefixExpr ρ groups eb hb]
  exact map_lvalB_closed_relL
    (qAtomFramesLive ρ Cf κ e σ hκσ Q crd spS legs idx Ψ Gm G_real dec hlive Sq hcov hcovB _ idx_lt).toAtomRelL
    _ (qLastAtoms_mem ρ groups hrun eb hb) t x

include hκσ G_real dec hlive hcov hcovB in
/-- **A record that is the average of the closed values of the padded blocks of type Q is a scaled fibre reading**
(Lemma 17.24; `qLinks_hrecP_of` with the frames `qAtomFramesLive`). -/
theorem qBfQ_record_mem {O : CodeOps F} (hO : OpsLiteral Cf O) (x₀ : J₀) (hL : LoopAverage Cf x₀)
    (groups : List (Group N W))
    (hrun : runLayers ρ.words [.even] (groups.flatMap (Group.layers ρ.words)) = some [])
    (idx_lt : ∀ a ∈ {a | a ∈ compiledAtomsS ρ (stdConfig ρ.words) groups}, ∀ i, idx a i < kt)
    (record : (Fin kt → Fin D) → L.K)
    (havg : ∀ (eb : Expr Tb.signature ([CompiledLetter.even].map ρ.letter)
        (([] : List (CompiledLetter N)).map ρ.letter)),
      buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) = some ⟨[], eb⟩ → ∀ z,
        κ (record z) = (Fintype.card J₀ : ℂ)⁻¹ *
          κ (∑ x : J₀, lvalB (padBlk (qBitEmbK Q.hμ spS) (qBfQ ρ κ spS (Q.W₀ crd) Sq z))
            (decorate (compiledRefs ρ (stdConfig ρ.words) groups) (prefixExpr ρ eb) 0 0)
            (atLabel x, ()) (atLabel x, ()))) :
    record = 0 ∨ record ∈ (readingFamily Cf (L.toMatrixValuePresentation D) κ e x₀ O hO).scaled.functions kt :=
  qLinks_hrecP_of ρ (fun t => padBlk (qBitEmbK Q.hμ spS) (qBfQ ρ κ spS (Q.W₀ crd) Sq t)) groups
    hrun record havg hO x₀ hL σ
    (qAtomFramesLive ρ Cf κ e σ hκσ Q crd spS legs idx Ψ Gm G_real dec hlive Sq hcov hcovB _ idx_lt)
    (fun eb hb => qLastAtoms_mem ρ groups hrun eb hb)

end Closed

section CutAssemblyQAvg

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0}
  (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (F : Alphabet (PLetter Lf.period))
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat F.dim W W)}
  {Rg : RegularFibre F J₀} (Pp : PlainPalette Rg line neutral evenSort reader) (gg : FibreGauge Rg)
  {Dp : ℕ} (C : CodeFibre (Pp.gauge gg).fibre Dp) (O : CodeOps F) (hO : OpsLiteral C O)
  (RQℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRQℓ : ∀ x, RReal (F := F) (RQℓ x))
  (RGℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hRGℓ : ∀ x, RReal (F := F) (RGℓ x))
  (gR : ∀ c : Fin (physTables T R).signature.coupons, RoleParity (physRoleOf T R c) →
    Mat F.dim (ofList (someL (physLetterT T R)) ((physTables T R).signature.input c))
      (ofList (someL (physLetterT T R)) ((physTables T R).signature.output c)))
  (hgR : ∀ c h, RReal (F := F) (gR c h))
  (hzero : ∀ X Y : Word (PLetter Lf.period), RReal (F := F) (0 : Mat F.dim X Y))
  {D : ℕ} [NeZero D] (rdF : ∀ x : Fin (physTables T R).letters, Fin D → ∀ b c : J₀,
    Matrix ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c)
      ((Pp.gauge gg).fibre.Idx (.letter (someL (physLetterT T R) x)) b c) ℂ)
  (rdℓ : ∀ x : Fin (physTables T R).letters, Mat F.dim (.letter (someL (physLetterT T R) x))
    (.tensor codeLetter (.letter (someL (physLetterT T R) x))))
  (hrdℓ : ∀ x, RReal (F := F) (rdℓ x)) (e : Fin D ≃ Fin Dp)

open scoped Notation.PΦ SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL Notation.PRo Notation.PKG
  Notation.PGr Notation.PEx

/-- **The positions of the code legs of the atoms of the compiled expression are below the number of tags**: at the
role atoms (`physRole_idx_lt`) and at the reader atoms (`physReader_idx_lt`). -/
theorem physKindG_idx_lt (G : NonemptyConnectedPublicGraphInput) :
    ∀ a ∈ {a | a ∈ compiledAtomsS PRo (stdConfig (PRo).words) (PGr G)}, ∀ i, (PKG a).idx i < tagCount (PEx G) := by
  intro a ha
  obtain ⟨⟨l, op, refs, t'⟩, hr, rfl⟩ := List.mem_map.mp ha
  cases op with
  | read x => exact physReader_idx_lt T R F Pp gg C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO G x t' ha
  | role k => exact physRole_idx_lt T R F Pp gg C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ hO G k refs ha

/-- **The fibre family of the configured data at the points of the tags in Kronecker coordinates.** -/
def physKFam (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) :
    ∀ (a : RefAtom (withReaders (physTables T R).signature)) (_ _ : J₀),
      Matrix (WordIdx (pdim PΦ PL) ((withReaders (physTables T R).signature).output a.1))
        (WordIdx (pdim PΦ PL) ((withReaders (physTables T R).signature).input a.1)) ℂ :=
  kronFam PΦ PL (inp := fun a : RefAtom (withReaders (physTables T R).signature) =>
      (withReaders (physTables T R).signature).input a.1)
    (out := fun a => (withReaders (physTables T R).signature).output a.1)
    (fun a => (PKG a).Ψ (tagPointAt (CompiledLetter Lf.period) e t ((PKG a).idx)))

variable {live : ∀ x, Fin (pdim PΦ PL x) → Prop} [∀ x, DecidablePred (live x)]
  {Cq : QCoordsK (liveCoords (fullCoords PΦ PL) live)} {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] {k : ℕ}
  (Q : QTuplesF Cq Gq k (sOf PRo)) {sd : ℕ} [NeZero sd] (crd : Gq × Fin k ↪ Fin sd)
  {dQ : Fin (physTables T R).letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf PRo x) × Fin (Cq.μx x))
  (hlive : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) a (b c : J₀) j i,
    (¬ AllLive (fullCoords PΦ PL) live ((withReaders (physTables T R).signature).output a.1) j ∨
      ¬ AllLive (fullCoords PΦ PL) live ((withReaders (physTables T R).signature).input a.1) i) →
      physKFam T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ e G t a b c j i = 0)
  (Sq : ∀ (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D),
    QSplitK (liveCoords (fullCoords PΦ PL) live) (liveFam (fullCoords PΦ PL) live
      (physKFam T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ e G t)) Cq)
  (hcov : ∀ G t a (b c : J₀) τ j i, (Sq G t).M₀ a b c τ j i ∈ R.L.complexEmbedding.range)
  (hcovB : ∀ G t a (b c : J₀) τ j i, (Sq G t).Bt a b c τ j i ∈ R.L.complexEmbedding.range)

/-- **The padded blocks of type Q of the atoms of the physical record at an input** (`qBfQ`, padded by the bit
embedding of the coordinates of type Q, `qBitEmbK`). -/
abbrev physQBlk (G : NonemptyConnectedPublicGraphInput) (t : Fin (tagCount (PEx G)) → Fin D) :=
  padBlk (qBitEmbK Q.hμ spS) (qBfQ PRo R.L.complexEmbedding spS (Q.W₀ crd) (Sq G) t)

set_option hygiene false in
local notation "PQB" => (physQBlk T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ e Q crd spS Sq)

/-- **The layers of the groups of the compiled expression run to the empty word.** -/
theorem physGroups_fit (G : NonemptyConnectedPublicGraphInput) :
    runLayers (PRo).words [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some [] :=
  compiledGroupsOf_run_of_correct (PRo).words Lf.toPeriodicLift.period_pos physCollect (physCollect_perm T R)
    (recordTreeCode_correct mapContourProgram G) legsOne_fst_all

set_option maxHeartbeats 420000 in
include hlive hcov hcovB in
/-- **The closed values of the padded blocks of type Q are those of the configured fibre family** (Lemma 17.27: the
same frames on the two ends of a matched wire): at every exterior label, the labelled value of the decorated prefix
state of all the groups at the padded blocks of type Q is, over the complex embedding, the labelled value of the
compiled expression at the fibre family of the configured data at the points of the tags. -/
theorem map_lvalB_physQ (G : NonemptyConnectedPublicGraphInput)
    (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
      (([] : List (CompiledLetter Lf.period)).map (PRo).letter))
    (hb : buildLayers PRo [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some ⟨[], eb⟩)
    (z : Fin (tagCount (PEx G)) → Fin D) (x : J₀) :
    R.L.complexEmbedding (lvalB (PQB G z) (decorate (compiledRefs PRo (stdConfig (PRo).words) (PGr G))
        (prefixExpr PRo eb) 0 0) (atLabel x, ()) (atLabel x, ())) =
      lvalB (fibreBlkΨ PΦ PL fun a => (PKG a).Ψ (tagPointAt (CompiledLetter Lf.period) e z ((PKG a).idx)))
        (compiledRefExpr PRo (stdConfig (PRo).words) (PGr G)) (atLabel x, ()) (atLabel x, ()) := by
  exact map_lvalB_qBfQ_closed PRo C R.L.complexEmbedding e R.σ R.hσ Q crd spS (fun a => (PKG a).legs)
    (fun a => (PKG a).idx) (fun a => (PKG a).Ψ) (fun a => (PKG a).G) (fun a => (PKG a).G_real) (fun a => (PKG a).dec)
    (hlive G) (Sq G) (hcov G) (hcovB G) (PGr G) (physGroups_fit T R G)
    (physKindG_idx_lt T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ G) eb hb z x

set_option maxHeartbeats 240000 in
include hlive hcov hcovB in
/-- **The record of the fibre tables is the average over the exterior labels of the closed values of the padded blocks
of type Q** (Theorem 17.23: only the final averaging sums the exterior label; Lemma 17.27): with the readers
`rdF` the components of `rdℓ`, absorbed by the controlled projectors `RQℓ` and the grade controlled projectors `RGℓ`,
and the laws of the grade controlled projectors at the collected blocks. -/
theorem physQ_tupleTagged_avg
    (hcomp : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀),
      codeCompOf C ⟨rdℓ x, (hrdℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hAbs : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) * rdF x v b c = rdF x v b c ∧
        rdF x v b c * codeCompOf C ⟨RQℓ x, (hRQℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hAbsG : ∀ (x : Fin (physTables T R).letters) (v : Fin D) (b c : J₀), IsSortT PRo x →
      codeCompOf C ⟨RGℓ x, (hRGℓ x).mem⟩ b c (e v) * rdF x v b c = rdF x v b c ∧
        rdF x v b c * codeCompOf C ⟨RGℓ x, (hRGℓ x).mem⟩ b c (e v) = rdF x v b c)
    (hBlk : ∀ bw : PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀,
      PhysLegLaw T R F O RGℓ gR ((PRo).coupon (.block bw)) 0 ((PRo).words bw).length)
    (G : NonemptyConnectedPublicGraphInput)
    (eb : Expr (physTables T R).signature ([CompiledLetter.even].map (PRo).letter)
      (([] : List (CompiledLetter Lf.period)).map (PRo).letter))
    (hb : buildLayers PRo [.even] ((PGr G).flatMap (Group.layers (PRo).words)) = some ⟨[], eb⟩)
    (z : Fin (tagCount (PEx G)) → Fin D) :
    tupleTagged (PEx G)
        (fun ℓ => taggedValue (fun _ => D) (pdim PΦ PL)
          (recMat PΦ (physLetterT T R)
            (couponGen (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR fun c h => (hgR c h).mem)
            (rootScale J₀ PRo)) (recTag PΦ (physLetterT T R) rdF) (PEx G) ℓ () ()) z =
      (Fintype.card J₀ : ℂ)⁻¹ * R.L.complexEmbedding (∑ x : J₀, lvalB (PQB G z)
        (decorate (compiledRefs PRo (stdConfig (PRo).words) (PGr G)) (prefixExpr PRo eb) 0 0)
        (atLabel x, ()) (atLabel x, ())) := by
  have hns := noSource_compiledRest PRo _
    (admissible_compiledGroupsOf Lf.toPeriodicLift.period_pos (PRo).words physCollect (physCode G))
  refine (recTupleTagged_compiledExpr PΦ (physLetterT T R) (fun c => RoleParity (physRoleOf T R c)) gR
    (fun c h => (hgR c h).mem) rdF PRo (stdConfig (PRo).words) (PGr G) hns z).trans ?_
  rw [map_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_lvalB_physQ T R F Pp gg C O hO RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdℓ hrdℓ e Q crd spS hlive Sq hcov hcovB G eb hb
    z x]
  exact (absorb_cfgFamily_atoms PRo (physRoleOf T R) PΦ PL (physPj T R F PΦ C RQℓ hRQℓ e z)
    (physPj T R F PΦ C RGℓ hRGℓ e z) (phys_h_pl T R F PΦ C RQℓ hRQℓ e z) (phys_h_pl T R F PΦ C RGℓ hRGℓ e z)
    (physFam T R F gR hgR PΦ rdF (List.ofFn z))
    (fun a => (PKG a).Ψ (tagPointAt (CompiledLetter Lf.period) e z ((PKG a).idx))) (physRoles_roleOf_coupon T R)
    (phys_h_rabs T R F PΦ C RQℓ hRQℓ gR hgR rdF e
      (fun x v b c hx => (hAbs x v b c hx).1) (fun x v b c hx => (hAbs x v b c hx).2) z)
    (phys_h_rabs T R F PΦ C RGℓ hRGℓ gR hgR rdF e
      (fun x v b c hx => (hAbsG x v b c hx).1) (fun x v b c hx => (hAbsG x v b c hx).2) z)
    (phys_hcomm T R F PΦ C RGℓ hRGℓ e gR hgR rdF (phys_blk_f T R F PΦ C O RGℓ hRGℓ e gR hgR rdF hO hzero hBlk) z)
    (PGr G) (groupKind_compiledGroupsOf Lf.toPeriodicLift.period_pos (PRo).words physCollect (physCode G))
    (physGroups_fit T R G)
    (fun a _ => phys_h_leg_g T R F PΦ C O RQℓ hRQℓ RGℓ hRGℓ gR hgR hzero rdF rdℓ hrdℓ hO e hcomp z a) x).symm

end CutAssemblyQAvg

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
