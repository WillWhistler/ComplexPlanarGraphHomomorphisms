module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFold
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandForm

/-!
# The relations of the nested fold of an island core

Lemma 14.36 (at a node with a fixed local map, R_(v,gamma) is the union, over the readings l at
its bounded local legs and occurrences and the nonzero directions of its children, scanned from the right
(each local leg and each nonzero child direction giving the next right block), that the transition table
sends to a nonzero row, of {local readings = l} and the direction fibres of the children at the columns
so fixed; at a word subdivision, R_(v,c) is the union over H of {l^(-1)(c) in H} and R_(t,b_H); at an
island coefficient, it is the support of the enlarged root row u_c), Lemma 14.37 (the enlarged recursion,
in which the old output of each child fixes the middle block; the exact ledger invariant: the probe
evaluator returns zero or a ledger times a representative).

The nodes of the enlarged tree of an island core are visited in the order of `siteDefs`, each with its part of the
tuple of codes, the offset of its word nodes, its right lift and twist of the walk, the label of the probe evaluator at
the lifts and its output selected word, as functions of the tuple (`CoreVisit`). The probe evaluator reads the nodes
at the lifts of the letters (`evalPL`, Section 14): a tensor product reads its left arm at the
left lift of the output of the right arm, at the twist `t s` and the label `top g · act t h`, `t` the twist of the right
arm. The support of a node at a column is the set of the tuples at which the probe evaluator returns a nonzero entry
there, at a column reached at its lift; its direction fibres are the sets where the entry has a given representative,
the node a given top label and the evaluator a given label (`CoreVisit.entryNZ`, `CoreVisit.entryDir`,
`coreDirCode`). The rows of one summand of Lemma 12.7 are the rows at one top label and one label: there the doubled row
`x x^*` is a linear reading of the doubled test through the matrix units moved by them (Lemma 14.37,
`MultLines.prowAt_doubled`). The kinds of the nodes (`coreKind`):

* the leaf coupons and the enlarged leaves of the decoders, read through finite tables of their readings;
* a local coupon followed by a node, a word subdivision and a tensor product of nodes;
* the two tensor products inside a word subdivision, around its child and its right outer identity, whose supports
  and directions are those of the child, and the outer identities, whose supports are empty;
* the first arms of the composites (the closure, local and strip coupons), with empty relations.

The output classes of the nodes are a family `oc` given with the visits (the classes of the selected output words).
The blocks of the walk are `coreBlkL`, `coreBlkC` and `coreBlkT`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs DenotesAt FibreRef)

/-! ## The kinds of the nodes -/

section Kinds

variable {n : ℕ} {S : CouponSignature n}

/-- **The kinds of the nodes of the enlarged tree of an island core** for the nested fold. -/
inductive CoreNodeKind
  | leaf
  | local
  | strip
  | tensor
  | outer
  | inner
  | ident
  | none
  deriving DecidableEq

/-- **The kind of a node** of the enlarged tree, by the labels of its coupons: a leaf coupon or the enlarged leaf of a
decoder; a local coupon followed by a node; a word subdivision; the tensor product of the left outer identity of a
subdivision and the rest; the tensor product of the child of a subdivision and its right outer identity; another tensor
product; an outer identity; any other node. -/
def coreKind (localL stripL leafL : ℕ → Bool) : CExpr S → CoreNodeKind
  | .table l _ _ => if leafL l then .leaf else .none
  | .identity _ => .ident
  | .comp (.table l s t) g =>
      if localL l then .local else if isStripC stripL (.comp (.table l s t) g) then .strip else .none
  | .comp f g => if isLeafC leafL (.comp f g) then .leaf else .none
  | .tensor (.identity _) (.tensor _ (.identity _)) => .outer
  | .tensor _ (.identity _) => .inner
  | .tensor _ _ => .tensor
  | _ => .none

end Kinds

/-! ## The data of the walk and of the probe evaluator -/

/-- **The data of the walk at the lifts**: the codes of the labels, the action of the lifts on the labels, the
permutations of the input and output words, the word program, the selection algebras at the tuples and the output
handle of the evaluator at the lifts. -/
structure CoreWalk {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {n : ℕ}
    (S : CouponSignature n) (H : Type) {readers : Fin n → ℕ} (d : ℕ)
    (mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))) (Z : Type) where
  code : R.Perms ↪ Fin d
  act : H → R.Perms → R.Perms
  inProgram : CExpr S → H
  outP : CExpr S → H
  ws : SymPlGH.Record.Direct.WordProgram
  AL : Z → LiftSelAlg n readers R.Perms H mv
  HoutL : (z : Z) → CExpr S → List (Fin d) → ℕ → H → (AL z).Sel → (AL z).Sel

/-- **The data of the probe evaluator at the lifts** at the tuples (Lemma 14.37; Section 14): the
probe tables, the tests
of the local maps and of the word subdivisions, and the handles of the local maps, of
the word subdivisions and of the leaves at every tuple, at a right lift, a label and a twist. -/
structure CoreEval {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ}
    {S : CouponSignature n} {H : Type} {readers : Fin n → ℕ} {d : ℕ}
    {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
    (Wk : CoreWalk R S H d mv Z) {laws : R.Laws} (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) (Λ : Type)
    [CommGroup Λ] (val : Λ →* L.Kˣ) where
  P : ProbeTables M hsize Λ val
  isLocal : CExpr S → Bool
  isStripP : CExpr S → Bool
  LH : Z → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → P.LEntry
  SH : (z : Z) → CExpr S → CExpr S → CExpr S → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (Wk.AL z).Sel →
    Fin M.blocks → (Fin M.blocks → P.Entry) → P.Entry
  PH : (z : Z) → CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (Wk.AL z).Sel → Fin M.blocks → P.Entry

/-- **The entry of the probe evaluator at the lifts** at a tuple (`evalPL`). -/
abbrev CoreEval.eval {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ}
    {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
    {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
    {Wk : CoreWalk R S H d mv Z} {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type}
    [CommGroup Λ] {val : Λ →* L.Kˣ} (E : CoreEval Wk M hsize Λ val) (z : Z) :
    CExpr S → List (Fin d) → ℕ → H → R.Perms → H → (Wk.AL z).Sel → Fin M.blocks → E.P.Entry :=
  evalPL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws (Wk.AL z) E.P E.isLocal E.isStripP (E.LH z) (E.SH z) (E.PH z)

/-! ## The labels of the directions -/

section Labels

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (P : ProbeTables M hsize Λ val)

/-- **The number of the labels of the directions** (Lemma 12.7: the parallel rows of one summand): the triples of a
representative of the probe bank, a top label and a twist. -/
def coreDirN : ℕ := Fintype.card (Fin P.n × R.Perms × R.Perms)

/-- **The code of the labels of the directions**: the triples of a representative, a top label and a twist. -/
def coreDirCode : Fin P.n × R.Perms × R.Perms ≃ Fin (coreDirN P) := Fintype.equivFin _

/-- The output left block of the representative of a label. -/
def coreDirOutLeft (j : Fin (coreDirN P)) : Fin M.blocks := P.outLeft ((coreDirCode P).symm j).1

/-- The left output of the coded direction `(r, τ, h)` is the left output of `r`. -/
theorem coreDirOutLeft_code (r : Fin P.n) (τ h : R.Perms) :
    coreDirOutLeft P (coreDirCode P (r, τ, h)) = P.outLeft r := by
  unfold coreDirOutLeft
  rw [Equiv.symm_apply_apply]

end Labels

/-! ## The visits of the nodes -/

/-- **A node of the enlarged tree read at the tuples**: the node with its offset, right lift, codes and input selection
of the evaluator at the lifts (`RowVisit`), the twist of the walk of `siteDefs`, and the label and the output selected
word of the probe evaluator at the lifts, as functions of the tuple. -/
structure CoreVisit {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L) {n : ℕ}
    (S : CouponSignature n) (H Z : Type) (d : ℕ) (Sel : Z → Type) where
  row : RowVisit S H Z Sel d
  s : H
  tw : Z → R.Perms
  sv : (z : Z) → Sel z

section Visits

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (Wk : CoreWalk R S H d mv Z)

namespace CoreVisit

/-- The visits of a walk. -/
abbrev Of : Type := CoreVisit R S H Z d (fun z => (Wk.AL z).Sel)

variable (v : Of Wk) (f g : CExpr S)

/-- The first arm of a composite: its node at the input of the composite, at the twists and output of the composite. -/
def armCL (_g : CExpr S) : Of Wk := ⟨v.row.compL Wk.AL f, v.s, v.tw, v.sv⟩

/-- The second arm of a composite: on the output of the first at the lifts, at the label and the twist `1` and the
output of the composite (the local composite step of `evalPL`). -/
def armCR : Of Wk :=
  ⟨v.row.compR Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL Wk.HoutL f g, 1, fun _ => 1, v.sv⟩

/-- The left arm of a tensor product (the tensor step of `evalPL`): at the left lift of the output of the right arm,
at the twist `t s` and the label `top g · act t h`, `t` the twist of the right arm, and on the first part of the
output. -/
def armTL : Of Wk :=
  ⟨v.row.tensorL Wk.code Wk.act Wk.inProgram Wk.outP Wk.ws Wk.AL f g, permTwist (Wk.inProgram g) (Wk.outP g) v.row.ρ * v.s,
    fun z => topCL Wk.code Wk.act Wk.inProgram Wk.outP g ((v.row.y z).drop (nVars f)) v.row.ρ *
      Wk.act (permTwist (Wk.inProgram g) (Wk.outP g) v.row.ρ) (v.tw z),
    fun z => (Wk.AL z).take (outLenC Wk.ws f) (v.sv z)⟩

/-- The right arm of a tensor product: at the twists of the tensor product and the rest of the output. -/
def armTR : Of Wk :=
  ⟨v.row.tensorR Wk.ws Wk.AL f g, v.s, v.tw, fun z => (Wk.AL z).drop (outLenC Wk.ws f) (v.sv z)⟩

/-- **The child of a word subdivision read from a tensor product around it**: at the tensor product of the left outer
identity and the rest, the left arm of its right arm; at the tensor product of the child and the right outer identity,
its left arm. -/
def stripChild : Of Wk :=
  match v.row.node with
  | .tensor (.identity w₁) (.tensor C (.identity w₂)) =>
      armTL Wk (armTR Wk v (.identity w₁) (.tensor C (.identity w₂))) C (.identity w₂)
  | .tensor C (.identity w₂) => armTL Wk v C (.identity w₂)
  | _ => v

end CoreVisit

end Visits

/-! ## The relations of the visits -/

section Family

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {Z : Type}
  (Wk : CoreWalk R S H d mv Z) (Ev : CoreEval Wk M hsize Λ val) (ok : H → Fin M.blocks → Prop) (D : Z → Prop)
  (localL stripL leafL : ℕ → Bool) {nC : ℕ} (oc : CoreVisit.Of Wk → Fin M.blocks → Fin nC → Z → Prop)

namespace CoreVisit

variable (v : Of Wk)

/-- **The entry of the probe evaluator at a node** at a tuple and a column: the evaluator at the lifts on the node at
its right lift, label and twist, with its codes, offset and output selected word at the tuple. -/
def entryOf (z : Z) (col : Fin M.blocks) : Ev.P.Entry :=
  Ev.eval z v.row.node (v.row.y z) v.row.off v.row.ρ (v.tw z) v.s (v.sv z) col

/-- **The support of the row of a node at a column** (Lemma 14.36: `R(v, c)`): at a column reached at its lift, the
tuples of the domain at which its entry is a ledger times a representative. -/
def entryNZ (col : Fin M.blocks) (z : Z) : Prop :=
  ok v.row.ρ col ∧ D z ∧ ∃ g r, entryOf Wk Ev v z col = some (some (g, r))

/-- **The top label of a node** at a tuple: the top label of the node at its right lift and codes (the top label `g`
of the twist `α_(g h)` of the units moved to the input, Lemma 14.37). -/
def topOf (z : Z) : R.Perms := topCL Wk.code Wk.act Wk.inProgram Wk.outP v.row.node (v.row.y z) v.row.ρ

/-- **The direction fibre of the row of a node at a column** (Lemma 14.36: `R(v, c, r)`, with the parallel rows of one
summand of Lemma 12.7): where its entry has the representative, the node has the top label and the
evaluator has the label
of the label `i` (`coreDirCode`). -/
def entryDir (col : Fin M.blocks) (i : Fin (coreDirN Ev.P)) (z : Z) : Prop :=
  ok v.row.ρ col ∧ D z ∧ (∃ g, entryOf Wk Ev v z col = some (some (g, ((coreDirCode Ev.P).symm i).1))) ∧
    topOf Wk v z = ((coreDirCode Ev.P).symm i).2.1 ∧ v.tw z = ((coreDirCode Ev.P).symm i).2.2

/-- **The supports of the blocks of the nested fold**: of its entry at a node read by the probe evaluator, of the child
at the tensor products inside a word subdivision, empty at the outer identities and the first arms. -/
def NzF (col : Fin M.blocks) (z : Z) : Prop :=
  match coreKind localL stripL leafL v.row.node with
  | .leaf | .local | .strip | .tensor => entryNZ Wk Ev ok D v col z
  | .outer | .inner => entryNZ Wk Ev ok D (stripChild Wk v) col z
  | .ident | .none => False

/-- **The directions of the blocks of the nested fold**, as the supports. -/
def DrF (col : Fin M.blocks) (r : Fin (coreDirN Ev.P)) (z : Z) : Prop :=
  match coreKind localL stripL leafL v.row.node with
  | .leaf | .local | .strip | .tensor => entryDir Wk Ev ok D v col r z
  | .outer | .inner => entryDir Wk Ev ok D (stripChild Wk v) col r z
  | .ident | .none => False

/-- **The output classes of the blocks of the nested fold**: the family `oc`, empty at the first arms. -/
def OcF (col : Fin M.blocks) (K : Fin nC) (z : Z) : Prop :=
  match coreKind localL stripL leafL v.row.node with
  | .none => False
  | _ => oc v col K z

/-- **The direction fibre at the code of a triple**: where the entry has the representative, the node the top label
and the evaluator the label of the triple. -/
theorem entryDir_code_iff (col : Fin M.blocks) (r : Fin Ev.P.n) (τ h : R.Perms) (z : Z) :
    entryDir Wk Ev ok D v col (coreDirCode Ev.P (r, τ, h)) z ↔
      ok v.row.ρ col ∧ D z ∧ (∃ g, entryOf Wk Ev v z col = some (some (g, r))) ∧ topOf Wk v z = τ ∧ v.tw z = h := by
  unfold entryDir
  rw [Equiv.symm_apply_apply]

/-- Every nonzero entry lies in the direction fibre of its representative, top label and label. -/
theorem entryDir_of_entry (col : Fin M.blocks) (z : Z) (hok : ok v.row.ρ col) (hz : D z) {g : Λ} {r : Fin Ev.P.n}
    (hg : entryOf Wk Ev v z col = some (some (g, r))) :
    entryDir Wk Ev ok D v col (coreDirCode Ev.P (r, topOf Wk v z, v.tw z)) z :=
  (entryDir_code_iff Wk Ev ok D v col r _ _ z).mpr ⟨hok, hz, ⟨g, hg⟩, rfl, rfl⟩

/-- **The support is the union of the direction fibres.** -/
theorem entryNZ_iff_exists_entryDir (col : Fin M.blocks) (z : Z) :
    entryNZ Wk Ev ok D v col z ↔ ∃ i, entryDir Wk Ev ok D v col i z := by
  constructor
  · rintro ⟨hok, hz, g, r, hg⟩
    exact ⟨_, entryDir_of_entry Wk Ev ok D v col z hok hz hg⟩
  · rintro ⟨i, hok, hz, ⟨g, hg⟩, -, -⟩
    exact ⟨hok, hz, g, _, hg⟩

end CoreVisit

end Family

/-! ## The blocks of the nodes -/

section Templates

variable {n : ℕ} {S : CouponSignature n} {H : Type} {r₀ : ℕ} (localL stripL leafL : ℕ → Bool) (nb nP nC : ℕ)

/-- The empty block. -/
def emptyBlock : FoldDefs r₀ := unionsBlock nb nP nC (fun _ => []) (fun _ _ => []) (fun _ _ => [])

/-- The output part of the block of a tensor product (Lemma 14.36, the concatenation): at a column and a class the union
over the classes `K'` of the output class `K'` of the right arm at the column and the output class of the left arm at
the representative of `K'`. -/
def tensorOut (repO : Fin nC → Fin nb) (bf bg : ℕ) (col : Fin nb) (K : Fin nC) : List (List ℕ) :=
  (List.finRange nC).map fun K' : Fin nC =>
    [bg + nb + nb * nP + ((col : ℕ) * nC + K'), bf + nb + nb * nP + ((repO K' : ℕ) * nC + K)]

variable (lSup : CExpr S → ℕ → ℕ → H → H → Fin nb → List (List ℕ))
  (lDir : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nP → List (List ℕ))
  (lOut : CExpr S → ℕ → ℕ → H → H → Fin nb → Fin nC → List (List ℕ))
  (idIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ)

/-- **The blocks of the leaves of the walk** at their root tokens: at a leaf coupon or a decoder leaf the unions of the
fibres of its readings given by `lSup`, `lDir`, `lOut` at its root token `t`, which names the leaf; at an outer
identity the word tables `idIdx` of its output; empty otherwise. -/
def coreBlkL (c : CExpr S) (t off : ℕ) (ρ s : H) : FoldDefs r₀ :=
  match coreKind localL stripL leafL c with
  | .leaf => unionsBlock nb nP nC (lSup c t off ρ s) (lDir c t off ρ s) (lOut c t off ρ s)
  | .ident => unionsBlock nb nP nC (fun _ => []) (fun _ _ => []) (fun col K => [[idIdx c off ρ s col K]])
  | _ => emptyBlock nb nP nC

variable (locSup : CExpr S → ℕ → H → H → ℕ → Fin nb → List (ℕ × Fin nP))
  (locDir : CExpr S → ℕ → H → H → ℕ → Fin nb → Fin nP → List (ℕ × Fin nP))
  (wtIdx : CExpr S → ℕ → H → H → Fin nb → Fin nC → ℕ) (repB : Fin nC → Fin nb)
  (sLab : CExpr S → ℕ → H → H → ℕ → Fin nb → ℕ) (dcode : Fin nP → Fin r₀)

/-- **The blocks of the composites**: at a local coupon followed by a node the unions over the pairs of a
fibre of its local reading and a direction of the node (`locSup`, `locDir`), and the output classes of the node; at a
word subdivision the union over the classes `K` of the word table `wtIdx` of its right outer word and the
support of the child at the representative of `K`, the directions as fibres of the labels `sLab` on the supports, and
the output classes of the second arm; empty otherwise. The local readings and the direction labels are named by the
block `bf` of the first arm, which names the composite. -/
def coreBlkC (c : CExpr S) (off : ℕ) (ρ s : H) (bf bg : ℕ) : FoldDefs r₀ :=
  match coreKind localL stripL leafL c with
  | .local => unionsBlock nb nP nC
      (fun col => (locSup c off ρ s bf col).map fun x => [x.1, bg + nb + (col * nP + x.2)])
      (fun col r => (locDir c off ρ s bf col r).map fun x => [x.1, bg + nb + (col * nP + x.2)])
      (fun col K => [[bg + nb + nb * nP + (col * nC + K)]])
  | .strip => fibresBlock nb nP nC (bg + coreWidth nb nP nC)
      (fun col => (List.finRange nC).map fun K : Fin nC => [wtIdx c off ρ s col K, bg + repB K]) (sLab c off ρ s bf)
      dcode
      (fun col K => [[bg + nb + nb * nP + (col * nC + K)]])
  | _ => emptyBlock nb nP nC

variable (tensPairs : CExpr S → ℕ → H → H → List (Fin nP × Fin nP))
  (tensDir : CExpr S → ℕ → H → H → Fin nP → List (Fin nP × Fin nP)) (outLeftB : Fin nP → Fin nb)
  (repO : Fin nC → Fin nb)

/-- **The blocks of the tensor products**: at a tensor product of nodes the unions over the pairs of a
direction `r'` of the right arm at the column and a direction of the left arm at the output left block of `r'`
(`tensPairs`, `tensDir` at the node, its offset, right lift and twist: the top label of the left arm is followed by
that of the right arm moved by the twist of the left arm); inside a word subdivision the supports and directions of the
child; the output classes by `tensorOut`; empty otherwise. -/
def coreBlkT (c : CExpr S) (off : ℕ) (ρ s : H) (bf bg : ℕ) : FoldDefs r₀ :=
  match coreKind localL stripL leafL c with
  | .tensor => unionsBlock nb nP nC
      (fun col => (tensPairs c off ρ s).map fun x =>
        [bg + nb + (col * nP + x.1), bf + nb + (outLeftB x.1 * nP + x.2)])
      (fun col r => (tensDir c off ρ s r).map fun x =>
        [bg + nb + (col * nP + x.1), bf + nb + (outLeftB x.1 * nP + x.2)])
      (tensorOut nb nP nC repO bf bg)
  | .outer => unionsBlock nb nP nC (fun col => [[bg + col]]) (fun col r => [[bg + nb + (col * nP + r)]])
      (tensorOut nb nP nC repO bf bg)
  | .inner => unionsBlock nb nP nC (fun col => [[bf + col]]) (fun col r => [[bf + nb + (col * nP + r)]])
      (tensorOut nb nP nC repO bf bg)
  | _ => emptyBlock nb nP nC

/-- The leaf block of a core has the core width. -/
theorem length_coreBlkL (c : CExpr S) (t off : ℕ) (ρ s : H) :
    (coreBlkL (r₀ := r₀) localL stripL leafL nb nP nC lSup lDir lOut idIdx c t off ρ s).length =
      coreWidth nb nP nC := by
  unfold coreBlkL emptyBlock
  split <;> exact length_unionsBlock nb nP nC _ _ _

/-- The composite block of a core has the core width. -/
theorem length_coreBlkC (c : CExpr S) (off : ℕ) (ρ s : H) (bf bg : ℕ) :
    (coreBlkC localL stripL leafL nb nP nC locSup locDir wtIdx repB sLab dcode c off ρ s bf bg).length =
      coreWidth nb nP nC := by
  unfold coreBlkC emptyBlock
  split
  · exact length_unionsBlock nb nP nC _ _ _
  · exact length_fibresBlock nb nP nC _ _ _ _ _
  · exact length_unionsBlock nb nP nC _ _ _

/-- The tensor block of a core has the core width. -/
theorem length_coreBlkT (c : CExpr S) (off : ℕ) (ρ s : H) (bf bg : ℕ) :
    (coreBlkT (r₀ := r₀) localL stripL leafL nb nP nC tensPairs tensDir outLeftB repO c off ρ s bf bg).length =
      coreWidth nb nP nC := by
  unfold coreBlkT emptyBlock
  split <;> exact length_unionsBlock nb nP nC _ _ _

end Templates

end SymPlGH.Evaluation.Odd.Record
