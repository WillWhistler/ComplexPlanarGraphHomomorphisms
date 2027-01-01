module

public import SymPlGH.Paper.Section14RecordMoveWBGlue
public import SymPlGH.Paper.Section14RecordMoveWBCode
public import SymPlGH.Decision.Even.Open.StateWBStep
public import SymPlGH.Paper.Section14OpenUnmarkedLiftInv
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts
public import SymPlGH.Paper.Section14RecordKitFormOps

/-!
# The unshaded bigon on records: the pieces and what each must give (Theorem 14.10)

The record operation of the unshaded bigon at a dart of the shore `L` is the composite of two stages, followed by
the normal form of the trees:

* **the clearing** (`clear`): the trees of the two vertices re-rooted at the surviving corners and cleared, the
  readout chains that lie in the bigon moved onto the edges of the bigon, and the two deleted corners carried past
  the stretches on the edges of the bigon; against the cleared state `wbClear` of the lifted state;
* **one term** (`term`): the base vector of the term moved out of the bigon, the string carried across the part of
  the face `F₁`, and the merge of the two shaded faces; against `wbTermNext` of the lifted state for the term of the
  stored base-vector form of the content of the bigon, on the darts of the cut.

Between the stages the record is compared with the cleaned state (`clean`: the marks stripped, the empty equality
tensors and their chains dropped) through a denotation with a fixed enumeration of the darts (`DenotesE`). The
stages keep the invariants of the run other than the normal form of the trees (`StageInv`). Each stage has its bounds
on the program and the expressions, in terms of the tree leaves `λ` of the record before the move (at most `2|G|`).

* `WBClearSpec`, `WBTermSpec`: what the two stages must give.
* `WBOneTerm`: the value of the unshaded bigon for one term given by the record (a fact of the open state).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The denotation with a given enumeration of the darts -/

/-- **An open state is the diagram of a record, with the enumeration `e` of the darts** (the conjuncts of `Denotes`,
the enumeration fixed). -/
def DenotesE (Kt : OpenKit) (K : RecordKit) (r : Record) (nm : Naming) {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    (e : Dt ≃ Fin r.graph.count) (st : OState Dt) : Prop :=
  K.A.dim = Kt.dim ∧
  ((∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0) ∧
    (∀ d, (e (st.S.right d)).val = r.graph.right.getD (e d) 0) ∧
    (∀ d, st.C.shore d = r.graph.shore.getD (e d) false) ∧
    (∀ d, st.C.faceColour d = r.graph.shaded.getD (e d) false) ∧
    (∀ d, st.black d = true → st.cname d = r.graph.cornerNames.getD (e d) 0) ∧
    (∃ vs : List (VRec Dt), vs.Perm st.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm))
        vs r.vertexTrees) ∧
    (∀ d, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes d)
        ((r.stretches.lookup (e d).val).getD [])) ∧
    ∃ outer inner, r.faces = outer :: inner ∧
      (∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws) ∧
  (∀ t ∈ r.strandTrees nm, ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), st.ltr a.1 = a.2) ∧
  (∀ t ∈ r.rtrees, ∀ o ∈ t.readoutLeaves,
    (names nm o.1 readSide 0 (r.program.word o.2.2.1).length).map st.ltr = r.program.word o.2.2.1) ∧
  st.legs.Perm ((r.ctrees nm).flatMap CTree.legs) ∧
  st.corners.Perm ((r.ctrees nm).flatMap CTree.leaves ++ st.verts.map fun v => st.cname v.root)

theorem DenotesE.denotes {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (h : DenotesE Kt K r nm e st) :
    Denotes Kt K r nm st := by
  obtain ⟨hdim, ⟨hL, hR, hS, hC, hN, hV, hFr, outer, inner, hfaces, hO, hW⟩, hlet, hro, hlegs, hcor⟩ := h
  exact ⟨hdim, ⟨e, hL, hR, hS, hC, hN, hV, hFr, outer, inner, hfaces, .inl hO, hW⟩, hlet, hro, hlegs, hcor⟩

/-- **A record with a dart described by a state is described with an enumeration of the darts**, the outer face
being the one face piece of the state. -/
theorem Denotes.exists_e {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {st : OState Dt} (h : Denotes Kt K r nm st)
    (hc : 0 < r.graph.count := by first | omega | (obtain ⟨hc₀, -⟩ := ‹SymPlGH.Paper.Section14Record.Applies _ _ _›; omega)) :
    ∃ e, DenotesE Kt K r nm e st := by
  obtain ⟨e, hL, hR, hS, hC, hN, hV, hFr, outer, inner, hfaces, hO, hW⟩ := h.darts
  rcases hO with hO | ⟨-, hc0, -⟩
  · exact ⟨e, h.dim, ⟨hL, hR, hS, hC, hN, hV, hFr, outer, inner, hfaces, hO, hW⟩, h.letters, h.readoutWords, h.legs,
      h.corners⟩
  · omega

/-! ## The invariants between the stages -/

/-- **The invariants that a record keeps between the stages of a move**: those of the run (`RunInv`) except the normal
form of the trees, and the program writing words of the listed letters. -/
structure StageInv (K : RecordKit) (letters : List ℕ) (r : Record) : Prop where
  backward : Backward r.program
  treesBelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length
  fit : ∀ t ∈ r.trees, t.ReadoutsFit r.program
  keyed : r.ItemsKeyed
  typed : r.WellTyped K
  exprsBelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  exprLinear : r.ExprsLinear
  exprBackward : r.ExprsBackward
  contentsFree : r.ContentsFree
  contentItems : r.ContentItems K
  stretchesKeyed : (r.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r.stretches, s.1 < r.graph.count
  facesNodup : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
    ∀ f ∈ r.faces, f.2.1.length = f.1.length
  keysNodup : (r.rtrees.flatMap RTree.keys).Nodup
  wordsNonempty : ∀ p < r.program.length, r.program.word p ≠ []
  formItems : ∀ fm ∈ r.forms, ∃ src tgt, r.exprLegs K fm.node = some ([], tgt) ∧
    r.exprLegs K fm.map = some (src, tgt)
  mapsFree : ∀ fm ∈ r.forms, fm.map ∉ r.exprs.flatMap ENode.argRefs ∧
    (fm.map ∈ r.exprs.flatMap ENode.mapRefs → ∃ b, r.exprs[fm.node]? = some (.apply fm.map b)) ∧
    ∀ f ∈ r.faces, fm.map ≠ f.2.2
  formsNodup : (r.forms.map BVForm.node).Nodup ∧ (r.forms.map BVForm.map).Nodup
  formsInBanks : ∀ fm ∈ r.forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
    ∀ N, fm.left = some N → K.bank false (K.wire N)
  formsGen : ∀ fm ∈ r.forms,
    K.gen (nodeValue K r fm.map).src (nodeValue K r fm.map).tgt (nodeValue K r fm.map).f
  exprTyped : r.ExprTyped K
  entriesStart : r.EntriesStart
  fixedArity : ∀ e ∈ r.exprs, match e with
    | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | _ => True
  programOn : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)
  itemsOfTrees : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems
  vertexLeaves : ∀ v ∈ r.vertexTrees, 0 < v.2.leaves ∨ v.2 = .equality .nil
  stretchesShaded : ∀ s ∈ r.stretches, r.graph.shaded.getD s.1 false = true
  contentLetters : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt.map (fun a => K.A.dim a.1) =
    (Record.faceReading f).flatMap fun it => (r.itemWord it).map fun a => K.A.dim a.1
  belowSep : r.BelowSep
  contentWord : ∀ f ∈ r.faces, (nodeValue K r f.2.2).tgt = (Record.faceReading f).flatMap r.itemWord

mutual
/-- A tree in normal form has a leaf. -/
theorem RTree.leaves_pos_normal : ∀ t : RTree, t.Normal → 0 < t.leaves
  | .equality cs, h => by
      simp only [RTree.Normal] at h
      simp only [RTree.leaves]
      cases cs with
      | nil => simp [RForest.length] at h
      | cons t rest => exact RForest.leaves_pos_normal (.cons t rest) h.2.2 (by simp)
  | .crossing _ _ _ c, h => by
      simp only [RTree.Normal] at h
      simp only [RTree.leaves]
      exact RTree.leaves_pos_normal c h.2
  | .readout _ _ _ _, _ => by simp [RTree.leaves]
  | .corner _, _ => by simp [RTree.leaves]

/-- A nonempty forest in normal form has a leaf. -/
theorem RForest.leaves_pos_normal : ∀ cs : RForest, cs.Normal → cs ≠ .nil → 0 < cs.leaves
  | .nil, _, h => absurd rfl h
  | .cons t _, h, _ => by
      simp only [RForest.Normal] at h
      have := RTree.leaves_pos_normal t h.1
      simp only [RForest.leaves]
      omega
end

/-- The invariants of the run give those between the stages. -/
theorem RunInv.stageInv {K : RecordKit} {letters : List ℕ} {r : Record} (h : RunInv K r)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) : StageInv K letters r :=
  ⟨h.backward, h.treesBelow, h.fit, h.keyed, h.typed, h.exprsBelow, h.exprLinear, h.exprBackward, h.contentsFree,
    h.contentItems, h.stretchesKeyed, h.facesNodup, h.keysNodup, h.wordsNonempty, h.formItems,
    h.mapsFree, h.formsNodup, h.formsInBanks, h.formsGen, h.exprTyped, h.entriesStart, h.fixedArity, hon,
    h.itemsOfTrees, fun v hv => Or.imp_left (RTree.leaves_pos_normal v.2) (h.normal.1 v hv), h.stretchesShaded,
    h.contentLetters, h.belowSep, h.contentWord⟩

/-! ## The bounds of the stages -/

/-- The program nodes the clearing writes, with three for each crossing it adds, at most, for `λ` tree leaves (the
normal form then pays for its merges and absorptions with these three, Table 14.count). -/
def clearProgramBound (lam : ℕ) : ℕ := 28 * lam + 6

/-- The program nodes the term writes, with three for each crossing it adds, at most, for `λ` tree leaves, besides five
for each dart of the remaining graph. -/
def termProgramBound (lam : ℕ) : ℕ := 39 * lam + 26

/-- The expression nodes the clearing writes, at most. -/
def clearExprBound (lam : ℕ) : ℕ := 64 * lam + 70

/-- The expression nodes the term writes, at most, besides six for each dart of the remaining graph. -/
def termExprBound (lam : ℕ) : ℕ := 78 * lam + 95

/-- The expression nodes the normal form of the trees writes, at most. -/
def normExprBound (lam : ℕ) : ℕ := 10 * lam + 20

/-- **The tree leaves of a record with the corner identity and the readout bound are at most `|V| + |E|`**: the
corner leaves and the vertices are half the darts, four times the readout leaves with the darts are at most
`4|V| + 2|E|`, and the darts at most `2|E|`. -/
theorem Record.treeLeaves_le_gsize {r : Record} {v e : ℕ}
    (hc : 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count) (hce : r.graph.count ≤ 2 * e)
    (hr : 4 * r.treeReadouts + r.graph.count ≤ 4 * v + 2 * e) : r.treeLeaves ≤ v + e := by
  rw [Record.treeLeaves_eq]
  omega

/-- **The stages and the normal form together stay within the printed increments** when the `λ` tree leaves are at
most `|G|` (`Record.treeLeaves_le_gsize`), the darts at most `2|G|` and `|G| > 0`: the program nodes with three for
each crossing of the input (at most `2λ` in normal form, `Record.treeCrossings_le`), and the expression nodes. -/
theorem stage_bounds (lam cnt g : ℕ) (h : lam ≤ g) (hc : cnt ≤ 2 * g) (hg : 0 < g) :
    clearProgramBound lam + termProgramBound lam + 5 * cnt + 3 * (2 * lam) ≤ 83 * g + 32 ∧
      clearExprBound lam + termExprBound lam + 6 * cnt + normExprBound lam ≤ 7 * (36 * g + 20) := by
  unfold clearProgramBound termProgramBound clearExprBound termExprBound normExprBound
  constructor <;> omega

/-! ## The disk after the clearing -/

/-- **The disk of the cleared record lies unrotated on the state's word**: the face of the record of the two darts
`φ i` and `i`, listed from `φ i`, reads, leg by leg, the first sides of the two stacks `psX` and `psY` of the cleared state (in this order, from the
start of its reading), and its content is a vector on the word `Y` of these legs. -/
def DiskUnrotated (K : RecordKit) (r : Record) (nm : Naming) (i : ℕ) (psX psY : StripStack) (Y : Word) : Prop :=
  ∃ f ∈ r.faces, i ∈ f.1 ∧ f.1 = [r.graph.F i, i] ∧
    readingLegs r.program nm (Record.faceReading f) = stackFirst psX ++ stackFirst psY ∧
    (nodeValue K r f.2.2).src = [] ∧ (nodeValue K r f.2.2).tgt = Y

/-- The name of a corner leaf, `none` for any other tree. -/
def RTree.cornerName? : RTree → Option ℕ
  | .corner c => some c
  | _ => none

mutual
/-- **The crossing just above the corner leaf `k`** of a tree: its key, node and passage. -/
def RTree.crossAt : RTree → ℕ → Option (ℕ × ℕ × Bool)
  | .equality cs, k => cs.crossAt k
  | .crossing key p inv c, k => if c.cornerName? = some k then some (key, p, inv) else c.crossAt k
  | .readout _ _ _ _, _ => none
  | .corner _, _ => none

/-- The crossing just above the corner leaf `k` in a forest. -/
def RForest.crossAt : RForest → ℕ → Option (ℕ × ℕ × Bool)
  | .nil, _ => none
  | .cons t rest, k =>
    match t.crossAt k with
    | some x => some x
    | none => rest.crossAt k
end

/-- **The stack on the stem of a corner of a cleared record**: in the tree of the vertex with the root `root`, the
corner leaf `k` is bare, and the stack has no legs, when the word of the stack `ps` is empty, and otherwise just below
one crossing whose string is the word of the stack, with the first and the second sides of the stack as its near and
far legs. -/
def StackShape (r : Record) (nm : Naming) (root k : ℕ) (ps : StripStack) : Prop :=
  ∃ w ∈ r.vertexTrees, w.1 = root ∧ k ∈ w.2.cornerNames ∧
    (stackWord ps = [] → w.2.crossAt k = none ∧ stackA ps = [] ∧ stackB ps = []) ∧
    (stackWord ps ≠ [] → ∃ κ p inv, w.2.crossAt k = some (κ, p, inv) ∧ crossWord r.program p inv = stackWord ps ∧
      names nm κ nearSide 0 (stackWord ps).length = stackA ps ∧
      names nm κ farSide 0 (stackWord ps).length = stackB ps)

/-- The vertex tree of the root `root`. -/
def Record.wbTreeAt (r : Record) (root : ℕ) : RTree :=
  ((r.vertexTrees.find? fun w => decide (w.1 = root)).map Prod.snd).getD (.corner 0)

/-- **The hanging trees** of a record: their number. -/
def Record.hangCount (r : Record) : ℕ := (r.stretches.map fun s => s.2.length).sum

theorem length_le_leaves_of_normal : ∀ l : List (Bool × RTree), (∀ t ∈ l, t.2.Normal) →
    l.length ≤ ((l.map Prod.snd).map RTree.leaves).sum
  | [], _ => by simp
  | t :: l, h => by
      have h₁ := RTree.leaves_pos_normal t.2 (h t List.mem_cons_self)
      have h₂ := length_le_leaves_of_normal l fun u hu => h u (List.mem_cons_of_mem _ hu)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

/-- **A record with its trees in normal form has at most as many hanging trees as tree leaves.** -/
theorem Record.hangCount_le {r : Record} (h : r.TreesNormal) : r.hangCount ≤ r.treeLeaves := by
  unfold Record.hangCount Record.treeLeaves Record.trees
  rw [List.map_append, List.sum_append]
  have key : ∀ l : List (ℕ × List (Bool × RTree)), (∀ s ∈ l, ∀ t ∈ s.2, t.2.Normal) →
      (l.map fun s => s.2.length).sum ≤ ((l.flatMap fun s => s.2.map Prod.snd).map RTree.leaves).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
        have h₁ := length_le_leaves_of_normal a.2 (hl a List.mem_cons_self)
        have h₂ := ih fun s hs => hl s (List.mem_cons_of_mem _ hs)
        omega
  have := key r.stretches h.2
  omega

/-- **The tree of the vertex of the root `root` is `T` or an equality tensor with `T` as its first further leg.** -/
def RootShape (r : Record) (root : ℕ) (T : RTree) : Prop :=
  r.wbTreeAt root = T ∨ ∃ rest, r.wbTreeAt root = .equality (.cons T rest)

/-- **The stack above the corner leaf `k`**: the bare leaf when the word of the stack `ps` is empty, otherwise one
crossing by the passage, by a node whose string is the word of the stack, just above the leaf. -/
def StackTop (r : Record) (k : ℕ) (ps : StripStack) (T : RTree) : Prop :=
  (stackWord ps = [] → T = .corner k) ∧
    (stackWord ps ≠ [] → ∃ κ p, T = .crossing κ p false (.corner k) ∧ r.program.word p = stackWord ps)

/-- **The trees of the two vertices of the bigon before the visit** (`d` at the root `rx`, `φ d` at the root `ry`):
the tree of `φ d` starts with the stack `ps` above the corner leaf `kb` of the deleted `Q` (`StackTop`), that of `d`
with the corner leaf `kz` of the deleted `P`, bare or just below one crossing. -/
def VisitShape (r : Record) (rx ry kb kz : ℕ) (ps : StripStack) : Prop :=
  (∃ T, RootShape r ry T ∧ StackTop r kb ps T) ∧
    ∃ A, RootShape r rx A ∧ (A = .corner kz ∨ ∃ κ p b, A = .crossing κ p b (.corner kz))

/-! ## The stages -/

section Specs

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (vac : Letter → ℕ → ℂ)

/-- **The clearing on records** (proof of Theorem 14.10, `Clearing`). Let the record `r`, its trees in normal form, describe the clean unmarked state
`st` with the enumeration `e`, let the lift of `st` at the white corner `c` of the outer face have a white bigon at
the dart `d` of `L`, and let `i = e d`. Let the letters have positive dimensions. With the operations `ops` of the kit on the base-vector forms (whose
rotations take inverse transports), `clear r i` describes, with some naming and the same enumeration, the
cleaned cleared state `clean ((st.liftAt c).wbClear Kt d)`, its disk unrotated on the state's word
(`DiskUnrotated`), the stacks on the stems of the deleted corners each one crossing or none (`StackShape`); it keeps the invariants between the stages, the dart
code, the exponent, the vertex trees' roots up to the re-rooting at `d` and `φ d`, the corner and readout leaves, and
it writes at most `clearProgramBound λ` program nodes, three for each crossing it adds counted in, and
`clearExprBound λ` expression nodes. -/
def WBClearSpec (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (clear : Record → ℕ → Record) : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt),
    KitLaws Kt letters decs → (∀ c ∈ letters, 0 < Kt.dim c) →
    ops.rotInv = true → PassLaws Kt letters → MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) →
    (∀ fm ∈ r.forms, OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left) →
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → st.Clean → StageInv K letters r → r.TreesNormal → r.FormsSound K Kt →
    st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (clear r (e d).val).graph.count),
      DenotesE Kt K (clear r (e d).val) nm' e' (clean ((st.liftAt c).wbClear Kt d)) ∧
      (∀ x, (e' x).val = (e x).val) ∧
      DiskUnrotated K (clear r (e d).val) nm' (e d).val ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d)
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d))) ∧
      StackShape (clear r (e d).val) nm' (e d).val
        (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
        ((st.liftAt c).wbPsX Kt d) ∧
      StackShape (clear r (e d).val) nm' (e (facePerm (st.liftAt c).S d)).val
        (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
        ((st.liftAt c).wbPsY Kt d) ∧
      VisitShape (clear r (e d).val) (e d).val (e (facePerm (st.liftAt c).S d)).val
        (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
        (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
        ((st.liftAt c).wbPsY Kt d) ∧
      (clear r (e d).val).hangCount ≤ r.hangCount + r.treeLeaves ∧
      StageInv K letters (clear r (e d).val) ∧ (clear r (e d).val).FormsSound K Kt ∧
      (clear r (e d).val).graph = r.graph ∧ (clear r (e d).val).q = r.q ∧
      (clear r (e d).val).treeCorners = r.treeCorners ∧ (clear r (e d).val).treeReadouts = r.treeReadouts ∧
      (clear r (e d).val).vertexTrees.length = r.vertexTrees.length ∧
      (clear r (e d).val).treeCrossings ≤ 2 * r.treeLeaves ∧
      (clear r (e d).val).programNodes + 3 * (clear r (e d).val).treeCrossings ≤
        r.programNodes + 3 * r.treeCrossings + clearProgramBound r.treeLeaves ∧
      (clear r (e d).val).exprNodes ≤ r.exprNodes + clearExprBound r.treeLeaves

/-- **One term on records** (proof of Theorem 14.10, `The content`, `The identity`, `The diagram`). Let the record
`r₁` (after the clearing) describe, with the enumeration `e`, the cleaned cleared state of the lift, with its base-vector
forms sound, its disk unrotated on the state's word (`DiskUnrotated`), the stacks of the deleted corners in the shape
`StackShape`, and its forms' displacement wires in the
banks (the base vector of a bank wire `N` being the vacuum of its letter `wire N`, and their maps generated maps), and
let `i = e d`. The term `termOf r₁ i` is a
one-term expansion of the map of the disk of the cleared
state (`NFExpansion`), and `term r₁ i` describes, with some naming and the enumeration of the cut by `ubCode`, the
cleaned state `clean ((st.liftAt c).wbUNext Kt vac d h (termOf r₁ i))` after the term; it keeps the invariants
between the stages and the sound forms, has the dart code `wbCode` (`ubCode` with the names of the merged corners), the exponent one
less, two corner leaves fewer,
the readout leaves and the vertex trees, and writes at most `termProgramBound λ` program nodes (three for each
crossing it adds counted in) with five more for every dart, and `termExprBound λ` with six more for every dart,
expression nodes. -/
def WBTermSpec (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    (bank : Bool → Letter → Prop) (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop)
    (wire : ℕ → Letter) (termOf : Record → ℕ → NFTerm) (term : Record → ℕ → Record) : Prop :=
  -- the base vector of a bank wire is the vacuum of its letter
  (∀ N, (bank true (wire N) ∨ bank false (wire N)) →
    (K.base N).src = [] ∧ (K.base N).tgt = [wire N] ∧ ∀ a, (K.base N).f [a] [] = vac (wire N) a) →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r₁ : Record) (nm : Naming)
    (e : Dt ≃ Fin r₁.graph.count) (ds : List Dt) (c d : Dt) (lam : ℕ),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    ∀ h : WBAt (st.liftAt c) d,
    DenotesE Kt K r₁ nm e (clean ((st.liftAt c).wbClear Kt d)) → StageInv K letters r₁ → r₁.FormsSound K Kt →
    DiskUnrotated K r₁ nm (e d).val ((st.liftAt c).wbPsX Kt d) ((st.liftAt c).wbPsY Kt d)
      (((st.liftAt c).wbClear Kt d).legWord
        (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d))) →
    StackShape r₁ nm (e d).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsX Kt d) →
    StackShape r₁ nm (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      ((st.liftAt c).wbPsY Kt d) →
    VisitShape r₁ (e d).val (e (facePerm (st.liftAt c).S d)).val
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.right d)))
      (((st.liftAt c).wbClear Kt d).cname ((st.liftAt c).S.left⁻¹ ((st.liftAt c).S.left⁻¹ d)))
      ((st.liftAt c).wbPsY Kt d) →
    r₁.hangCount ≤ 2 * lam → 2 * (r₁.treeCorners + r₁.vertexTrees.length) = r₁.graph.count →
    -- the displacement wires of the stored forms are bank wires
    (∀ fm ∈ r₁.forms, (∀ N, fm.right = some N → bank true (wire N)) ∧ (∀ N, fm.left = some N → bank false (wire N))) →
    -- the maps of the stored forms are generated maps
    (∀ fm ∈ r₁.forms, GenMap (nodeValue K r₁ fm.map).src (nodeValue K r₁ fm.map).tgt (nodeValue K r₁ fm.map).f) →
    r₁.treeLeaves ≤ lam → r₁.treeCrossings ≤ 2 * lam → r₁.treeReadouts ≤ lam → 0 < r₁.q →
    NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [termOf r₁ (e d).val] ∧
    ∃ (nm' : Naming) (e' : (h.move.cut (st.liftAt c).C).Dart ≃ Fin (term r₁ (e d).val).graph.count),
      DenotesE Kt K (term r₁ (e d).val) nm' e' (clean ((st.liftAt c).wbUNext Kt vac d h (termOf r₁ (e d).val))) ∧
      StageInv K letters (term r₁ (e d).val) ∧ (term r₁ (e d).val).FormsSound K Kt ∧
      (term r₁ (e d).val).graph = wbCode r₁.graph (e d).val ∧ (term r₁ (e d).val).q + 1 = r₁.q ∧
      (term r₁ (e d).val).treeCorners + 2 = r₁.treeCorners ∧
      (term r₁ (e d).val).treeReadouts = r₁.treeReadouts ∧
      (term r₁ (e d).val).vertexTrees.length = r₁.vertexTrees.length ∧
      (term r₁ (e d).val).programNodes + 3 * (term r₁ (e d).val).treeCrossings ≤
        r₁.programNodes + 3 * r₁.treeCrossings + termProgramBound lam + 5 * r₁.graph.count ∧
      (term r₁ (e d).val).exprNodes ≤ r₁.exprNodes + termExprBound lam + 6 * r₁.graph.count

/-- **The normal form of the trees of a record** (proof of Lemma 14.23, `Trees`; for the normalizer's lane): a record
that describes a state with no ghost (`NoGhost`) with the enumeration `e` and keeps the invariants between the stages
becomes a record of the
run (trees in normal form) describing the same state, with the same dart code, exponent, corner and readout leaves and
vertex trees, at most as many tree leaves, at most `normExprBound λ` more expression nodes, and no more program nodes
and three times the crossings than before (each merge or absorption writes at most three nodes for the crossing it
removes). -/
def NormRecSpec (normRec : Record → Record) : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count),
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → NoGhost st → StageInv K letters r → r.FormsSound K Kt →
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (normRec r).graph.count),
      DenotesE Kt K (normRec r) nm' e' st ∧ RunInv K (normRec r) ∧
      (∀ p < (normRec r).program.length, MagicBlocks.OnWord letters ((normRec r).program.word p)) ∧
      (normRec r).FormsSound K Kt ∧ (normRec r).graph = r.graph ∧ (normRec r).q = r.q ∧
      (normRec r).treeCorners = r.treeCorners ∧ (normRec r).treeReadouts = r.treeReadouts ∧
      (normRec r).vertexTrees.length = r.vertexTrees.length ∧ (normRec r).treeLeaves ≤ r.treeLeaves ∧
      (normRec r).programNodes + 3 * (normRec r).treeCrossings ≤ r.programNodes + 3 * r.treeCrossings ∧
      (normRec r).exprNodes ≤ r.exprNodes + normExprBound r.treeLeaves

/-- **The unshaded bigon for one term**, on the open state (for the open-state lanes): under the laws of the kit and
the white laws, for a white bigon of the lift
and a one-term expansion of the map of its cleared disk, the cleaned state after that term keeps the invariant, and
the value is `q⁻¹` times its value. -/
def WBOneTerm (clean : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → OState E)
    (bank : Bool → Letter → Prop) (GenMap : Word → Word → (List ℕ → List ℕ → ℂ) → Prop) : Prop :=
  KitLaws Kt letters decs → WhiteLaws Kt decs PM bank vac GenMap →
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (ds : List Dt) (c d : Dt) (τ : NFTerm),
    UInv Kt letters decs PM st → st.Clean → st.pieces = [.face ds] → LiftSpot st ds c →
    ∀ h : WBAt (st.liftAt c) d,
    NFExpansion Kt.dim Kt.q Kt.pass bank vac GenMap
        (((st.liftAt c).wbClear Kt d).legWord
          (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)))
        ((st.liftAt c).wbClearR Kt d) [τ] →
    UInv Kt letters decs PM (clean ((st.liftAt c).wbUNext Kt vac d h τ)) ∧
      uvalue Kt st = (Kt.q : ℂ)⁻¹ * uvalue Kt (clean ((st.liftAt c).wbUNext Kt vac d h τ))

end Specs

end SymPlGH.Paper.Section14Record
