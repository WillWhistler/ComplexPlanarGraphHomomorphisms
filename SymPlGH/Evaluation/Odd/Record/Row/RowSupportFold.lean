module

public import SymPlGH.Evaluation.Odd.Record.Row.RowFold
public import SymPlGH.Evaluation.Odd.Record.TokenWalkP

/-!
# The support as a fold over the rows of the nodes

Lemma 12.9 (witness functions of the supports for `phi_kappa` (Lemma 12.4) are computed
in polynomial time, bottom-up; the support of `F` is the support of the root row at the column of the root pair,
with the witness function of the leaves) and Lemma 15.23, with the witness sets of Lemma 12.4.

The definitions of the fold at a context are, in order:

* the definitions before the nodes (`preProgram`): the domain, the fibres of the readings and the word tables, each naming
  earlier definitions only, read by their own relations;
* the blocks of the nodes reached from the root, in postorder, over the postfix tokens (`EvenProg.siteDefsProgram`): the
  blocks of the composites and the tensor products from fixed templates (`rowBlockCP`, `rowBlockTP`), and the leaf
  blocks;
* the root definitions (`rootP`), at the index after the blocks of the nodes, the last of which is the support.

A family of relations satisfying the identities of every definition is assembled from the relations of the definitions
before the nodes, the supports and the output classes of the nodes (`rowRels`) and the relations of the root
(`RowSupportData.AllRel`); the hypotheses of the fold follow from `foldHyps_of_denote`, the unions of the blocks of the
nodes being preserved as supports and output classes of the nodes (`RowSupportData.supportFold`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record (RecordFrameCode RecordFrameFor recordFrameCodeBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef FoldHyps FoldRel foldDefsBits SupportFoldProgram
  DenotesAt Denotes denotesAt_foldRel denotes_of_denotesAt foldRel_eq_of_denote foldHyps_of_denote)
open EvenProg (SubAt rootAt)

/-! ## The blocks of the composites and the tensor products as programs -/

section BlockPrograms

variable {r₀ : ℕ} (nb nC : ℕ) (rep : Fin nC → Fin nb)

/-- **The template of the block of a composite**: at a column the offsets of the column in the blocks of the two arms;
at a column and a class the offset of the output class in the block of the second arm. -/
def rowTmplC : List (List (List (Bool × ℕ))) :=
  List.ofFn (fun col : Fin nb => [[(false, (col : ℕ)), (true, (col : ℕ))]]) ++
    List.ofFn (fun p : Fin (nb * nC) => [[(true, nb + (p : ℕ))]])

/-- **The template of the block of a tensor product**, the right arm second. -/
def rowTmplT : List (List (List (Bool × ℕ))) :=
  List.ofFn (fun col : Fin nb => List.ofFn fun K : Fin nC =>
      [(true, nb + (col * nC + K)), (true, (col : ℕ)), (false, (rep K : ℕ))]) ++
    List.ofFn (fun p : Fin (nb * nC) => List.ofFn fun K' : Fin nC =>
      [(true, nb + (outCol nb nC p * nC + K')), (false, nb + (rep K' * nC + outCls nb nC p))])

/-- Placing the comparison template gives the comparison block row. -/
theorem placeTemplate_rowTmplC (bf bg : ℕ) :
    EvenProg.placeTemplate bf bg (rowTmplC nb nC) = rowBlockC (r₀ := r₀) nb nC bf bg := by
  simp [EvenProg.placeTemplate, rowTmplC, rowBlockC, List.map_ofFn, Function.comp_def, Nat.add_assoc]

/-- Placing the test template gives the test block row. -/
theorem placeTemplate_rowTmplT (bf bg : ℕ) :
    EvenProg.placeTemplate bf bg (rowTmplT nb nC rep) = rowBlockT (r₀ := r₀) nb nC rep bf bg := by
  simp [EvenProg.placeTemplate, rowTmplT, rowBlockT, List.map_ofFn, Function.comp_def, Nat.add_assoc]

variable {E : Type} (eE : BitEncoding E) (H : Type) [Fintype H]

-- the bits of the input of a block of a node with two arms: the environment, the site and the starts of the arms
local notation "AB" => prodBitEncoding eE (prodBitEncoding (EvenProg.siteDBits H) (prodBitEncoding NB NB))

/-- **The blocks of the composites as a program**: the template placed at the blocks of the arms. -/
def rowBlockCP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀) AB (foldDefsBits r₀) :=
  EvenProg.placeTemplateProgram ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))) (constant _ _ (rowTmplC nb nC))

/-- **The blocks of the tensor products as a program**: the template placed at the blocks of the arms. -/
def rowBlockTP : Program (E × ((ℕ × ℕ × H × H) × (ℕ × ℕ))) (FoldDefs r₀) AB (foldDefsBits r₀) :=
  EvenProg.placeTemplateProgram ((projectFirst _ _).comp ((projectSecond _ _).comp (projectSecond _ _)))
    ((projectSecond _ _).comp ((projectSecond _ _).comp (projectSecond _ _))) (constant _ _ (rowTmplT nb nC rep))

/-- Running `rowBlockCP` gives the comparison block row. -/
theorem rowBlockCP_run (e : E) (y : ℕ × ℕ × H × H) (bf bg : ℕ) :
    (rowBlockCP (r₀ := r₀) nb nC eE H).run (e, (y, (bf, bg))) = rowBlockC nb nC bf bg := by
  rw [rowBlockCP, EvenProg.placeTemplateProgram_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run, constant_run]
  exact placeTemplate_rowTmplC nb nC bf bg

/-- Running `rowBlockTP` gives the test block row. -/
theorem rowBlockTP_run (e : E) (y : ℕ × ℕ × H × H) (bf bg : ℕ) :
    (rowBlockTP (r₀ := r₀) nb nC rep eE H).run (e, (y, (bf, bg))) = rowBlockT nb nC rep bf bg := by
  rw [rowBlockTP, EvenProg.placeTemplateProgram_run]
  simp only [Program.comp_run, projectFirst_run, projectSecond_run, constant_run]
  exact placeTemplate_rowTmplT nb nC rep bf bg

end BlockPrograms

/-! ## The data of the fold at the contexts -/

section Data

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {Context : Type} (bits : BitEncoding Context) (q r₀ : ℕ) (op : Fin q → Fin q → Fin q → Fin q)
  (arity : Context → ℕ) (support : (x : Context) → (Fin (arity x) → Fin q) → Prop)
  {n : ℕ} (S : CouponSignature n) (H : Type) [Group H] [Fintype H] {readers : Fin n → ℕ} {d : ℕ}
  (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : Context → CExpr S → H)
  (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)
  (mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
  (nb nC : ℕ) (rep : Fin nC → Fin nb) (ρ₀ σ₀ : H) {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)

/-- **A support in the form of the fold over the rows of the nodes at every context** (Lemmas 12.4, 12.9 and 15.23):
the nodes of the text at the context (its word program, selection algebras, output handles and root node on the tuples
of the arity of the context), a domain with its labels and their query, the supports and the output classes of the
nodes, the leaf blocks and the relations of the root definitions; the programs on an environment read off the context
(the tokens, the data at a token, the leaf blocks, the definitions before the nodes and the root definitions) and a
program of a frame of the domain. The facts: the root node is at the expression of the tokens, the
data at the roots of the subterms are those of the subterms, the leaf blocks are unions of their width; the frame and
the preservation of the domain, the query reads the labels; the definitions before the nodes name earlier ones, their
unions are preserved and their fibres are fibres of label congruences; the leaf blocks denote the supports and the
output classes of the leaves, and those of the composites and the tensor products satisfy the identities of their
blocks; the supports and the output classes of the reached nodes are preserved; the root definitions are unions denoting
their relations from the block of the root node, these relations are preserved, and the support is the last of them. -/
structure RowSupportData where
  ws : Context → SymPlGH.Record.Direct.WordProgram
  AL : (x : Context) → (Fin (arity x) → Fin q) → LiftSelAlg n readers R.Perms H mv
  HoutL : (x : Context) → (z : Fin (arity x) → Fin q) → CExpr S → List (Fin d) → ℕ → H → (AL x z).Sel →
    (AL x z).Sel
  v₀ : (x : Context) → RowVisit S H (Fin (arity x) → Fin q) (fun z => (AL x z).Sel) d
  D : (x : Context) → (Fin (arity x) → Fin q) → Prop
  lab : (x : Context) → ℕ → (Fin (arity x) → Fin q) → Fin r₀
  query : Program ((Context × ℕ) × List (Fin q)) (Fin r₀)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) (finBitEncoding r₀)
  supp : (x : Context) → RowVisit S H (Fin (arity x) → Fin q) (fun z => (AL x z).Sel) d → Fin nb →
    (Fin (arity x) → Fin q) → Prop
  outR : (x : Context) → RowVisit S H (Fin (arity x) → Fin q) (fun z => (AL x z).Sel) d → Fin nb → Fin nC →
    (Fin (arity x) → Fin q) → Prop
  blkL : Context → CExpr S → ℕ → ℕ → H → H → FoldDefs r₀
  rootRels : (x : Context) → List ((Fin (arity x) → Fin q) → Prop)
  envProgram : Program Context E bits eE
  toksP : Program E (List A) eE (listBitEncoding eA)
  tagP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB
  startP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB
  offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB
  islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB
  inPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)
  outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)
  blockLP : Program (E × (ℕ × ℕ × H × H)) (FoldDefs r₀) (prodBitEncoding eE (EvenProg.siteDBits H))
    (foldDefsBits r₀)
  preProgram : Program E (FoldDefs r₀) eE (foldDefsBits r₀)
  rootP : Program (E × ℕ) (FoldDefs r₀) (prodBitEncoding eE NB) (foldDefsBits r₀)
  frameP : Program Context (RecordFrameCode q) bits (recordFrameCodeBits q)
  off₀ : ∀ x, offP.run (envProgram.run x, 0) = (v₀ x).off
  ρ₀_eq : ∀ x, (v₀ x).ρ = ρ₀
  len : ∀ x, (toksP.run (envProgram.run x)).length = (v₀ x).node.tokens.length
  tagC : ∀ x f g q' v, SubAt (v₀ x).node 0 0 (.comp f g) q' v → tagP.run (envProgram.run x, rootAt q' (.comp f g)) = 8
  tagT : ∀ x f g q' v, SubAt (v₀ x).node 0 0 (.tensor f g) q' v →
    tagP.run (envProgram.run x, rootAt q' (.tensor f g)) = 9
  tagL : ∀ x s q' v, SubAt (v₀ x).node 0 0 s q' v → IsLeafC s →
    tagP.run (envProgram.run x, rootAt q' s) ≠ 8 ∧ tagP.run (envProgram.run x, rootAt q' s) ≠ 9
  isl : ∀ x f g q' v, SubAt (v₀ x).node 0 0 (.comp f g) q' v →
    islP.run (envProgram.run x, rootAt q' (.comp f g)) = (island (.comp f g) || occReadNode carries f g)
  start : ∀ x s q' v, SubAt (v₀ x).node 0 0 s q' v → startP.run (envProgram.run x, rootAt q' s) = q'
  inPt : ∀ x s q' v, SubAt (v₀ x).node 0 0 s q' v → inPtP.run (envProgram.run x, rootAt q' s) = inProgram x s
  outPt : ∀ x s q' v, SubAt (v₀ x).node 0 0 s q' v → outPtP.run (envProgram.run x, rootAt q' s) = outP x s
  offC : ∀ x f g q' v, SubAt (v₀ x).node 0 0 (.comp f g) q' v →
    offP.run (envProgram.run x, q' + f.tokens.length) = offP.run (envProgram.run x, q') + nWord f
  offT : ∀ x f g q' v, SubAt (v₀ x).node 0 0 (.tensor f g) q' v →
    offP.run (envProgram.run x, q' + f.tokens.length) = offP.run (envProgram.run x, q') + nWord f
  blockL : ∀ x s q' v, SubAt (v₀ x).node 0 0 s q' v → IsEvalLeaf carries island s → ∀ (ρ σ : H),
    blockLP.run (envProgram.run x, (rootAt q' s, offP.run (envProgram.run x, q'), ρ, σ)) =
      blkL x s (rootAt q' s) (offP.run (envProgram.run x, q')) ρ σ
  lenL : ∀ x c t off ρ s, (blkL x c t off ρ s).length = rowWidth nb nC
  unionsL : ∀ x c t off ρ s, ∀ df ∈ blkL x c t off ρ s, df.2 = none
  domFor : ∀ x, RecordFrameFor (D x) (frameP.run x)
  domClosed : ∀ x, PreservesRelation op (D x)
  read : ∀ x ℓ (a : Fin (arity x) → Fin q), query.run ((x, ℓ), List.ofFn a) = lab x ℓ a
  preRefs : ∀ x i (h : i < (preProgram.run (envProgram.run x)).length), ∀ pc ∈ (preProgram.run (envProgram.run x))[i].1,
    pc.1 = [] ∧ ∀ j ∈ pc.2, j < i
  preFib : ∀ x i (h : i < (preProgram.run (envProgram.run x)).length), ∀ ref ∈ (preProgram.run (envProgram.run x))[i].2, ref.1 < i
  preClosed : ∀ x i (h : i < (preProgram.run (envProgram.run x)).length), (preProgram.run (envProgram.run x))[i].2 = none →
    PreservesRelation op (FoldRel (D x) (fun _ _ => False) (lab x) (preProgram.run (envProgram.run x)) i)
  preCong : ∀ x i (h : i < (preProgram.run (envProgram.run x)).length), ∀ ref ∈ (preProgram.run (envProgram.run x))[i].2,
    LabelCongruence op (FoldRel (D x) (fun _ _ => False) (lab x) (preProgram.run (envProgram.run x)) ref.1) (lab x ref.2.1)
  leaves : ∀ x v t, RowVisitsAt code act (inProgram x) (outP x) (ws x) (AL x) (HoutL x) carries island (v₀ x) v t →
    IsEvalLeaf carries island v.node → ∀ (s : H) (B : ℕ) (rel : ℕ → (Fin (arity x) → Fin q) → Prop),
      (∀ j < (preProgram.run (envProgram.run x)).length,
        rel j = FoldRel (D x) (fun _ _ => False) (lab x) (preProgram.run (envProgram.run x)) j) →
      (preProgram.run (envProgram.run x)).length ≤ B → BlockRel nb nC (rel := rel) B (supp x v) (outR x v) →
        DenotesAt (D x) (lab x) B (blkL x v.node (rootAt t v.node) v.off v.ρ s) rel
  comp : ∀ x v f g, RowVisits code act (inProgram x) (outP x) (ws x) (AL x) (HoutL x) carries island (v₀ x) v →
    v.node = .comp f g → (island (.comp f g) || occReadNode carries f g) = false → ∀ col z,
      supp x v col z ↔ D x z ∧ supp x (v.compL (AL x) f) col z ∧
        supp x (v.compR code act (inProgram x) (outP x) (ws x) (AL x) (HoutL x) f g) col z
  compO : ∀ x v f g, RowVisits code act (inProgram x) (outP x) (ws x) (AL x) (HoutL x) carries island (v₀ x) v →
    v.node = .comp f g → (island (.comp f g) || occReadNode carries f g) = false → ∀ col K z,
      outR x v col K z ↔ D x z ∧ outR x (v.compR code act (inProgram x) (outP x) (ws x) (AL x) (HoutL x) f g) col K z
  tens : ∀ x v f g, RowVisits code act (inProgram x) (outP x) (ws x) (AL x) (HoutL x) carries island (v₀ x) v →
    v.node = .tensor f g → ∀ col z,
      supp x v col z ↔ D x z ∧ ∃ K, outR x (v.tensorR (ws x) (AL x) f g) col K z ∧
        supp x (v.tensorR (ws x) (AL x) f g) col z ∧
          supp x (v.tensorL code act (inProgram x) (outP x) (ws x) (AL x) f g) (rep K) z
  tensO : ∀ x v f g, RowVisits code act (inProgram x) (outP x) (ws x) (AL x) (HoutL x) carries island (v₀ x) v →
    v.node = .tensor f g → ∀ col K z,
      outR x v col K z ↔ D x z ∧ ∃ K', outR x (v.tensorR (ws x) (AL x) f g) col K' z ∧
        outR x (v.tensorL code act (inProgram x) (outP x) (ws x) (AL x) f g) (rep K') K z
  closedS : ∀ x v, RowVisits code act (inProgram x) (outP x) (ws x) (AL x) (HoutL x) carries island (v₀ x) v → ∀ col,
    PreservesRelation op (supp x v col)
  closedO : ∀ x v, RowVisits code act (inProgram x) (outP x) (ws x) (AL x) (HoutL x) carries island (v₀ x) v → ∀ col K,
    PreservesRelation op (outR x v col K)
  rootLen : ∀ x B, (rootP.run (envProgram.run x, B)).length = (rootRels x).length
  rootNe : ∀ x, rootRels x ≠ []
  rootUnions : ∀ x B, ∀ df ∈ rootP.run (envProgram.run x, B), df.2 = none
  root : ∀ x (B : ℕ) (rel : ℕ → (Fin (arity x) → Fin q) → Prop),
    (∀ j < (preProgram.run (envProgram.run x)).length,
      rel j = FoldRel (D x) (fun _ _ => False) (lab x) (preProgram.run (envProgram.run x)) j) →
    (preProgram.run (envProgram.run x)).length + rowWidth nb nC ≤ B →
    BlockRel nb nC (rel := rel) (B - rowWidth nb nC) (supp x (v₀ x)) (outR x (v₀ x)) → RelsAt rel B (rootRels x) →
      DenotesAt (D x) (lab x) B (rootP.run (envProgram.run x, B)) rel
  rootClosed : ∀ x, ∀ P ∈ rootRels x, PreservesRelation op P
  last : ∀ x z, support x z ↔ (rootRels x).getLast (rootNe x) z

end Data

namespace RowSupportData

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {Context : Type} {bits : BitEncoding Context} {q r₀ : ℕ} {op : Fin q → Fin q → Fin q → Fin q}
  {arity : Context → ℕ} {support : (x : Context) → (Fin (arity x) → Fin q) → Prop}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : Context → CExpr S → H}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {nb nC : ℕ} {rep : Fin nC → Fin nb} {ρ₀ : H} {E A : Type} {eE : BitEncoding E} {eA : BitEncoding A}
  (Dt : RowSupportData bits q r₀ op arity support S H code act inProgram outP carries island mv nb nC rep ρ₀ eE eA)
  (σ₀ : H)

/-- The definitions before the nodes at a context. -/
abbrev pre (x : Context) : FoldDefs r₀ := Dt.preProgram.run (Dt.envProgram.run x)

/-- The relations of the blocks of the nodes reached from the root at a context. -/
abbrev rels (x : Context) : List ((Fin (arity x) → Fin q) → Prop) :=
  rowRels code act (inProgram x) (outP x) (Dt.ws x) (Dt.AL x) (Dt.HoutL x) carries island nb nC (Dt.supp x) (Dt.outR x)
    (Dt.v₀ x)

/-- The definitions of the nodes reached from the root at a context, after the definitions before the nodes. -/
abbrev nodes (x : Context) : FoldDefs r₀ :=
  siteDefs (rowWidth nb nC) (inProgram x) (outP x) carries island (fun _ _ _ _ bf bg => rowBlockC nb nC bf bg)
    (fun _ _ _ _ bf bg => rowBlockT nb nC rep bf bg) (Dt.blkL x) (Dt.v₀ x).node 0 (Dt.v₀ x).off ρ₀ σ₀
    (Dt.pre x).length

/-- **The definitions of the nodes as a program**, from the root site `(ρ₀, σ₀)`. -/
def nodesP : Program E (FoldDefs r₀) eE (foldDefsBits r₀) :=
  (EvenProg.siteDefsProgram eE eA Dt.toksP Dt.tagP Dt.startP Dt.offP Dt.islP (rowWidth nb nC) (rowBlockCP nb nC eE H)
    (rowBlockTP nb nC rep eE H) Dt.blockLP).comp ((Program.identity eE).fanout
      (((lengthFramedList _).comp Dt.preProgram).fanout
        (EvenProg.sitesP eE eA Dt.toksP Dt.tagP Dt.startP Dt.islP Dt.inPtP Dt.outPtP ρ₀ σ₀)))

/-- Running the nodes program gives the nodes. -/
theorem nodesP_run (x : Context) : (Dt.nodesP σ₀).run (Dt.envProgram.run x) = Dt.nodes σ₀ x := by
  simp only [nodesP, Program.comp_run, Program.fanout_run, Program.identity_run, lengthFramedList_run]
  rw [EvenProg.siteDefsProgram_run, EvenProg.sitesP_run, Dt.len x]
  rw [siteDefsT_eq (rowWidth nb nC) (inProgram x) (outP x) carries island (fun _ _ _ _ bf bg => rowBlockC nb nC bf bg)
    (fun _ _ _ _ bf bg => rowBlockT nb nC rep bf bg) (Dt.blkL x) (fun p => Dt.tagP.run (Dt.envProgram.run x, p))
    (fun p => Dt.startP.run (Dt.envProgram.run x, p)) (fun p => Dt.islP.run (Dt.envProgram.run x, p))
    (fun p => Dt.inPtP.run (Dt.envProgram.run x, p)) (fun p => Dt.outPtP.run (Dt.envProgram.run x, p))
    (fun p => Dt.offP.run (Dt.envProgram.run x, p))
    (fun y bf bg => (rowBlockCP nb nC eE H).run (Dt.envProgram.run x, (y, (bf, bg))))
    (fun y bf bg => (rowBlockTP nb nC rep eE H).run (Dt.envProgram.run x, (y, (bf, bg))))
    (fun y => Dt.blockLP.run (Dt.envProgram.run x, y)) (Dt.v₀ x).node (Dt.tagC x) (Dt.tagT x) (Dt.tagL x) (Dt.isl x)
    (Dt.start x) (Dt.inPt x) (Dt.outPt x) (Dt.offC x) (Dt.offT x)
    (fun _ _ _ _ _ _ _ _ _ => rowBlockCP_run nb nC eE H _ _ _ _)
    (fun _ _ _ _ _ _ _ _ _ => rowBlockTP_run nb nC rep eE H _ _ _ _) (Dt.blockL x)
    (fun _ _ _ _ bf bg => length_rowBlockC nb nC bf bg) (fun _ _ _ _ bf bg => length_rowBlockT nb nC rep bf bg)
    (Dt.lenL x)]
  simp only [Dt.off₀ x]

/-- There is one node per relation. -/
theorem length_nodes (x : Context) : (Dt.nodes σ₀ x).length = (Dt.rels x).length := by
  dsimp only [nodes, rels]
  rw [length_siteDefs (rowWidth nb nC) (inProgram x) (outP x) carries island _ _ (Dt.blkL x)
    (fun _ _ _ _ bf bg => length_rowBlockC nb nC bf bg) (fun _ _ _ _ bf bg => length_rowBlockT nb nC rep bf bg)
    (Dt.lenL x)]
  unfold rowRels
  rw [length_rowRelsAux]

/-- **The definitions of the fold as a program**: the definitions before the nodes, those of the nodes and the root
definitions after them. -/
def defsProgram : Program Context (FoldDefs r₀) bits (foldDefsBits r₀) :=
  (EvenProg.appP Dt.preProgram (EvenProg.appP (Dt.nodesP σ₀) (Dt.rootP.comp ((Program.identity eE).fanout
    (EvenProg.addP ((lengthFramedList _).comp Dt.preProgram) ((lengthFramedList _).comp (Dt.nodesP σ₀))))))).comp Dt.envProgram

/-- Running the definitions program gives the prefix definitions, the nodes and the root
definitions. -/
theorem defsProgram_run (x : Context) :
    (Dt.defsProgram σ₀).run x = Dt.pre x ++ (Dt.nodes σ₀ x ++
      Dt.rootP.run (Dt.envProgram.run x, (Dt.pre x).length + (Dt.nodes σ₀ x).length)) := by
  simp only [defsProgram, Program.comp_run, EvenProg.appP_run, Program.fanout_run, Program.identity_run,
    EvenProg.addP_run, lengthFramedList_run, nodesP_run]

/-- **The relations of the definitions of the fold**: those of the definitions before the nodes, the supports and the
output classes of the nodes, and the relations of the root definitions. -/
def AllRel (x : Context) : ℕ → (Fin (arity x) → Fin q) → Prop := fun j =>
  if j < (Dt.pre x).length then FoldRel (Dt.D x) (fun _ _ => False) (Dt.lab x) (Dt.pre x) j
  else if j < (Dt.pre x).length + (Dt.rels x).length then
    (Dt.rels x).getD (j - (Dt.pre x).length) (fun _ => False)
  else (Dt.rootRels x).getD (j - ((Dt.pre x).length + (Dt.rels x).length)) (fun _ => False)

/-- On the prefix definitions, the combined relation is the fold relation of the prefix. -/
theorem allRel_pre (x : Context) :
    ∀ j < (Dt.pre x).length, Dt.AllRel x j = FoldRel (Dt.D x) (fun _ _ => False) (Dt.lab x) (Dt.pre x) j := by
  intro j hj
  unfold AllRel
  rw [ite_eq_left hj]

/-- The relations of the row hold after the prefix definitions. -/
theorem relsAt_rels (x : Context) : RelsAt (Dt.AllRel x) (Dt.pre x).length (Dt.rels x) := by
  intro j hj
  unfold AllRel
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The root relations hold after the prefix definitions and the relations. -/
theorem relsAt_rootRels (x : Context) :
    RelsAt (Dt.AllRel x) ((Dt.pre x).length + (Dt.rels x).length) (Dt.rootRels x) := by
  intro j hj
  unfold AllRel
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The row width is at most the number of relations. -/
theorem rowWidth_le_rels (x : Context) : rowWidth nb nC ≤ (Dt.rels x).length := by
  dsimp only [rels]
  unfold rowRels
  rw [length_rowRelsAux]
  exact Nat.le_mul_of_pos_right _ (one_le_evalVisits carries island _)

/-- **The definitions of the fold denote the relations `AllRel`.** -/
theorem denotesAt_all (x : Context) :
    DenotesAt (Dt.D x) (Dt.lab x) 0 (Dt.pre x ++ (Dt.nodes σ₀ x ++
      Dt.rootP.run (Dt.envProgram.run x, (Dt.pre x).length + (Dt.nodes σ₀ x).length))) (Dt.AllRel x) := by
  have hpre := Dt.allRel_pre x
  refine DenotesAt.append (denotesAt_foldRel (Dt.preRefs x) (Dt.preFib x) hpre) ?_
  rw [Nat.zero_add]
  refine DenotesAt.append ?_ ?_
  · have h := denotesAt_siteDefs code act (inProgram x) (outP x) (Dt.ws x) (Dt.AL x) (Dt.HoutL x) carries island nb nC rep
      (Dt.supp x) (Dt.outR x) (Dt.blkL x) (Dt.v₀ x) (Dt.pre x).length (Dt.lenL x)
      (fun v t hv hl s B hB hb => Dt.leaves x v t hv hl s B (Dt.AllRel x) hpre hB hb) (Dt.comp x) (Dt.compO x)
      (Dt.tens x) (Dt.tensO x) (Dt.v₀ x).node (Dt.v₀ x) 0 RowVisitsAt.root rfl σ₀ (Dt.pre x).length le_rfl
      (Dt.relsAt_rels x)
    rw [Dt.ρ₀_eq x] at h
    exact h
  · rw [Dt.length_nodes σ₀ x]
    have hW := Dt.rowWidth_le_rels x
    have hpe : (Dt.pre x).length = (Dt.preProgram.run (Dt.envProgram.run x)).length := rfl
    refine Dt.root x _ (Dt.AllRel x) hpre (by omega) ?_ (Dt.relsAt_rootRels x)
    exact blockRel_of_relsAt_rowRels code act (inProgram x) (outP x) (Dt.ws x) (Dt.AL x) (Dt.HoutL x) carries island nb nC
      (Dt.supp x) (Dt.outR x) (Dt.v₀ x) (Dt.relsAt_rels x)

/-- **The unions of the fold are preserved**: those before the nodes by hypothesis, the supports and the output
classes of the reached nodes, and the relations of the root definitions. -/
theorem closed_all (x : Context) :
    ∀ i (h : i < (Dt.pre x ++ (Dt.nodes σ₀ x ++
        Dt.rootP.run (Dt.envProgram.run x, (Dt.pre x).length + (Dt.nodes σ₀ x).length))).length),
      (Dt.pre x ++ (Dt.nodes σ₀ x ++
        Dt.rootP.run (Dt.envProgram.run x, (Dt.pre x).length + (Dt.nodes σ₀ x).length)))[i].2 = none →
      PreservesRelation op (Dt.AllRel x i) := by
  intro i h hn
  have hall := h
  rw [List.length_append, List.length_append, Dt.length_nodes σ₀ x, Dt.rootLen] at hall
  unfold AllRel
  split_ifs with h₁ h₂
  · rw [List.getElem_append_left h₁] at hn
    exact Dt.preClosed x i h₁ hn
  · have hj : i - (Dt.pre x).length < (Dt.rels x).length := by omega
    have hmem : (Dt.rels x).getD (i - (Dt.pre x).length) (fun _ => False) ∈ Dt.rels x := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    rcases mem_rowRels code act (inProgram x) (outP x) (Dt.ws x) (Dt.AL x) (Dt.HoutL x) carries island nb nC (Dt.supp x)
        (Dt.outR x) (Dt.v₀ x) (Dt.v₀ x).node (Dt.v₀ x) RowVisits.root rfl _ hmem with
      ⟨v', col, hv', e⟩ | ⟨v', col, K, hv', e⟩
    · rw [e]
      exact Dt.closedS x v' hv' col
    · rw [e]
      exact Dt.closedO x v' hv' col K
  · have hj : i - ((Dt.pre x).length + (Dt.rels x).length) < (Dt.rootRels x).length := by omega
    have hmem : (Dt.rootRels x).getD (i - ((Dt.pre x).length + (Dt.rels x).length)) (fun _ => False) ∈
        Dt.rootRels x := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    exact Dt.rootClosed x _ hmem

/-- **The fibres of the fold are fibres of label congruences**: all of them are definitions before the nodes. -/
theorem cong_all (x : Context) :
    ∀ i (h : i < (Dt.pre x ++ (Dt.nodes σ₀ x ++
        Dt.rootP.run (Dt.envProgram.run x, (Dt.pre x).length + (Dt.nodes σ₀ x).length))).length),
      ∀ ref ∈ (Dt.pre x ++ (Dt.nodes σ₀ x ++
        Dt.rootP.run (Dt.envProgram.run x, (Dt.pre x).length + (Dt.nodes σ₀ x).length)))[i].2,
      LabelCongruence op (Dt.AllRel x ref.1) (Dt.lab x ref.2.1) := by
  intro i h ref href
  by_cases h₁ : i < (Dt.pre x).length
  · rw [List.getElem_append_left h₁] at href
    have hlt := Dt.preFib x i h₁ ref href
    rw [Dt.allRel_pre x ref.1 (lt_trans hlt h₁)]
    exact Dt.preCong x i h₁ ref href
  · exfalso
    rw [List.getElem_append_right (by omega)] at href
    have hi : i - (Dt.pre x).length < (Dt.nodes σ₀ x ++
        Dt.rootP.run (Dt.envProgram.run x, (Dt.pre x).length + (Dt.nodes σ₀ x).length)).length := by
      simp only [List.length_append] at h ⊢
      omega
    have hmem := List.getElem_mem hi
    have hnone : ((Dt.nodes σ₀ x ++ Dt.rootP.run (Dt.envProgram.run x,
        (Dt.pre x).length + (Dt.nodes σ₀ x).length))[i - (Dt.pre x).length]'hi).2 = none := by
      rcases List.mem_append.mp hmem with hm | hm
      · exact siteDefs_unions (inProgram x) (outP x) carries island nb nC rep (Dt.blkL x) (Dt.unionsL x) _ _ _ _ _ _ _ hm
      · exact Dt.rootUnions x _ _ hm
    rw [hnone] at href
    exact absurd href (by simp)

/-- **The support as a fold over the rows of the nodes** (Lemmas 12.4, 12.9 and 15.23): the domain, no base
relation, the labels and their query, the frame of the domain, and the definitions before the nodes, of the nodes from
the root site `(ρ₀, σ₀)`, and of the root. -/
def supportFold : SupportFoldProgram bits q r₀ op arity support where
  dom := Dt.D
  base := fun _ _ _ => False
  lab := Dt.lab
  query := Dt.query
  frames := Dt.frameP.fanout (constant bits _ [])
  defs := Dt.defsProgram σ₀
  hyps := fun x => by
    simp only [Program.fanout_run, constant_run]
    rw [Dt.defsProgram_run σ₀ x]
    exact foldHyps_of_denote (Dt.domFor x) (Dt.domClosed x) (denotes_of_denotesAt (Dt.denotesAt_all σ₀ x))
      (Dt.closed_all σ₀ x) (Dt.cong_all σ₀ x) (fun _ _ ref _ a _ => Dt.read x ref.2.1 a)
  nonempty := fun x => by
    rw [Dt.defsProgram_run σ₀ x]
    intro h
    have hl := congrArg List.length h
    have hne := List.length_pos_of_ne_nil (Dt.rootNe x)
    rw [List.length_append, List.length_append, Dt.rootLen, List.length_nil] at hl
    omega
  last := fun x z => by
    have hD := denotes_of_denotesAt (Dt.denotesAt_all σ₀ x)
    have hne := List.length_pos_of_ne_nil (Dt.rootNe x)
    have hlen := Dt.length_nodes σ₀ x
    rw [Dt.last x z, Dt.defsProgram_run σ₀ x]
    rw [foldRel_eq_of_denote hD _ (by rw [List.length_append, List.length_append, Dt.rootLen]; omega)]
    rw [List.length_append, List.length_append, Dt.rootLen, hlen]
    unfold AllRel
    rw [ite_eq_right (by omega), ite_eq_right (by omega), List.getLast_eq_getElem,
      List.getD_eq_getElem _ _ (by omega)]
    have e : (Dt.pre x).length + ((Dt.rels x).length + (Dt.rootRels x).length) - 1 -
        ((Dt.pre x).length + (Dt.rels x).length) = (Dt.rootRels x).length - 1 := by omega
    rw [getElem_congr_idx e]

end RowSupportData

end SymPlGH.Evaluation.Odd.Record
