module

public import SymPlGH.Paper.Section14RecordInterface
public import SymPlGH.Even.Direct.StripCat
public import SymPlGH.Even.Direct.Seed.SeedWords
public import SymPlGH.Paper.Section14RecordTreeClean

/-!
# The diagram that a record describes, and the normal form of its trees (Lemma 14.23)

A record (proof of Lemma 14.23) stores the strings by reference. The diagram it describes has one leg for each letter
of the string of each item: the leg of the `i`-th letter of the near side of the crossing with key `κ`, of its far
side, or of the string of the readout leaf with key `κ`, is named `nm κ s i` with `s = 0, 1, 2` (`Naming`). A tree of
the record is a tree of the diagram (`RTree.toCTree`):

* an equality tensor is a COPY vertex;
* a crossing by the string `W` of a node of the program (its dual for the inverse passage) is a strip through `W`,
  with the legs of the near side first in the contour;
* a readout leaf `k` that has absorbed `depth` crossings stands on a node whose string is `X^∨ Z X`, `X` the string of
  the last crossing absorbed and `Z` the string before it (`peel`), and it is the strip through `X` around the readout
  on `Z`, down to the listed readout `k` (`readoutC`);
* a corner leaf is a leaf.

Two trees of the diagram *agree* when they have the same contour, the same words and the same values (`CTree.Agrees`).
`Denotes` says that an open state is the diagram of a record: the darts and the drawing, the trees of the vertices
(agreeing with those of the record) and of the stretches, the readings and contents of the unshaded faces (the first
face being the outer face), the letters of the legs, the legs and the corners.

The normal form (proof of Lemma 14.23, `Trees`) is reached by four operations, none of which changes a value:

* an equality tensor with two legs is removed (`toCTree_dropEquality_val`);
* an equality tensor at a further leg of an equality tensor is merged into it (`CForest.val_splice`);
* two crossings that follow each other on a leg are one crossing by the concatenated string (`strip_strip_val`);
* a crossing next to a readout leaf is absorbed into it (the tree of the diagram is the same, with the legs renamed).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped BigOperators

/-! ## Legs and trees -/

/-- **The names of the legs**: `nm κ s i` is the leg of the `i`-th letter of the near side (`s = 0`), the far side
(`s = 1`) of the crossing with key `κ`, or of the string of the readout leaf with key `κ` (`s = 2`). -/
abbrev Naming := ℕ → ℕ → ℕ → ℕ

/-- The code of the near side of a crossing. -/
def nearSide : ℕ := 0
/-- The code of the far side of a crossing. -/
def farSide : ℕ := 1
/-- The code of a readout leaf. -/
def readSide : ℕ := 2

/-- The names of `len` consecutive letters from `start`. -/
def names (nm : Naming) (key side start len : ℕ) : List ℕ := (List.range len).map fun i => nm key side (start + i)

theorem length_names (nm : Naming) (key side start len : ℕ) : (names nm key side start len).length = len := by
  simp [names]

/-- The node of the program at an address (the empty word off the program). -/
def nodeAt (ws : WordProgram) (p : ℕ) : WordNode ℕ ℕ := ws.getD p .empty

/-- The string of a crossing: the string of its node, or its dual for the inverse passage. -/
def crossWord (ws : WordProgram) (p : ℕ) (inv : Bool) : Word :=
  if inv then WordNode.dualWord (ws.word p) else ws.word p

/-- **The absorbed crossings of a readout leaf**: from the node of a readout leaf with `depth` absorbed crossings,
the strings `X` of these crossings, the last absorbed first, and the node of the listed readout. A node
`cat (cat X' Z) X` gives `X` and continues at `Z`. -/
def peel (ws : WordProgram) : ℕ → ℕ → List Word × ℕ
  | p, 0 => ([], p)
  | p, d + 1 =>
    match nodeAt ws p with
    | .cat l x =>
      match nodeAt ws l with
      | .cat _ z => (ws.word x :: (peel ws z d).1, (peel ws z d).2)
      | _ => ([], p)
    | _ => ([], p)

/-- **The tree of a readout leaf** with key `key` and listed readout `k`, the absorbed strings `Xs` (the last
absorbed first), its legs being the letters `start, …, start + len - 1` of its string. -/
def readoutC (nm : Naming) (key k : ℕ) : List Word → ℕ → ℕ → CTree
  | [], start, len => .decoder k (names nm key readSide start len)
  | X :: Xs, start, len =>
    .strip X (names nm key readSide start X.length) (names nm key readSide (start + (len - X.length)) X.length)
      (readoutC nm key k Xs (start + X.length) (len - 2 * X.length))

mutual
/-- **The tree of the diagram** that a tree of the record stands for. -/
def RTree.toCTree (ws : WordProgram) (nm : Naming) : RTree → CTree
  | .equality cs => .copy (cs.toCForest ws nm)
  | .crossing key p inv c =>
    .strip (crossWord ws p inv) (names nm key nearSide 0 (crossWord ws p inv).length)
      (names nm key farSide 0 (crossWord ws p inv).length) (c.toCTree ws nm)
  | .readout key k p d => readoutC nm key k (peel ws p d).1 0 (ws.word p).length
  | .corner c => .leaf c

/-- The forest of the diagram that a forest of the record stands for. -/
def RForest.toCForest (ws : WordProgram) (nm : Naming) : RForest → CForest
  | .nil => .nil
  | .cons t rest => .cons (t.toCTree ws nm) (rest.toCForest ws nm)
end

/-- **Two trees of the diagram of the side `s` agree**: the same contour, the same word and the same value at the
strand of `s`, at every colour of the root below `q`. -/
def CTree.Agrees (Kt : OpenKit) (s : Bool) (t t' : CTree) : Prop :=
  t.items = t'.items ∧ t.word (Kt.strand s) = t'.word (Kt.strand s) ∧
    ∀ (p : ℕ), p < Kt.q → ∀ κ ℓ : ℕ → ℕ, CTree.val (Kt.strand s) t p κ ℓ = CTree.val (Kt.strand s) t' p κ ℓ

/-- The strips of a stack, outermost first: each with its word and the legs of its two sides. -/
abbrev StripStack := List (Word × List ℕ × List ℕ)

/-- A stack of strips on a tree, outermost first. -/
def stackOn : StripStack → CTree → CTree
  | [], C => C
  | (W, a, b) :: ps, C => .strip W a b (stackOn ps C)

/-- The word of the one strip that a stack is, innermost first. -/
def stackWord : StripStack → Word
  | [] => []
  | (W, _, _) :: ps => stackWord ps ++ W

/-- The legs of the first side of the one strip that a stack is: outermost first. -/
def stackA : StripStack → List ℕ
  | [] => []
  | (_, a, _) :: ps => a ++ stackA ps

/-- The legs of the second side of the one strip that a stack is: innermost first. -/
def stackB : StripStack → List ℕ
  | [] => []
  | (_, _, b) :: ps => stackB ps ++ b

/-- The sides of every strip of a stack have one leg for each letter of its word. -/
def SidesOK (ps : StripStack) : Prop := ∀ x ∈ ps, x.2.1.length = x.1.length ∧ x.2.2.length = x.1.length

/-- The forest of the children of a COPY vertex followed by more children. -/
def forestApp : CForest → CForest → CForest
  | .nil, ys => ys
  | .cons t rest, ys => .cons t (forestApp rest ys)

mutual
/-- **A tree of a record has the structure of a tree of the state** (record tree on the left): the same leaves and
decoders; a strip of the record is a stack of strips of the state; a COPY vertex is a COPY vertex, child by child,
where a nonempty COPY child of the state may be spliced into its parent. The state tree is compared after
`CTree.clean` (empty COPY children dropped, a COPY vertex with one child replaced by that child). -/
inductive CTree.Merged : CTree → CTree → Prop
  | leaf (k : ℕ) : CTree.Merged (.leaf k) (.leaf k)
  | decoder (d : ℕ) (a : List ℕ) : CTree.Merged (.decoder d a) (.decoder d a)
  | strip (ps : StripStack) (c C : CTree) : ps ≠ [] → SidesOK ps → CTree.Merged c C →
      CTree.Merged (.strip (stackWord ps) (stackA ps) (stackB ps) c) (stackOn ps C)
  | copy (cs CS : CForest) : CForest.MergedF cs CS → CTree.Merged (.copy cs) (.copy CS)

/-- The children of COPY vertices, child by child, a COPY child of the state spliced into its parent. -/
inductive CForest.MergedF : CForest → CForest → Prop
  | nil : CForest.MergedF .nil .nil
  | cons (t T : CTree) (ts TS : CForest) : CTree.Merged t T → CForest.MergedF ts TS →
      CForest.MergedF (.cons t ts) (.cons T TS)
  | splice (cs inner rest : CForest) : inner ≠ .nil → CForest.MergedF cs (forestApp inner rest) →
      CForest.MergedF cs (.cons (.copy inner) rest)
end

/-- **A tree of the state of the side `s` matches a tree of a record**: they agree, and the record tree has the
structure of the cleaned state tree. -/
def CTree.Matches (Kt : OpenKit) (s : Bool) (T t : CTree) : Prop :=
  CTree.Agrees Kt s T t ∧ CTree.Merged t T.clean

/-- The code of the side of an item. -/
def RItem.sideCode (it : RItem) : ℕ :=
  match it.side with
  | some false => nearSide
  | some true => farSide
  | none => readSide

/-- **The legs of an item**: one for each letter of its string. -/
def RItem.legs (ws : WordProgram) (nm : Naming) (it : RItem) : List ℕ :=
  names nm it.key it.sideCode 0 (ws.word it.node).length

/-- The legs of a reading, in order. -/
def readingLegs (ws : WordProgram) (nm : Naming) (rd : List RItem) : List ℕ := rd.flatMap (RItem.legs ws nm)

/-- The darts of a list of dart numbers, read through an enumeration of the darts. -/
def dartsOf {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m) (ds : List ℕ) : List Dt :=
  ds.filterMap fun i => if h : i < m then some (e.symm ⟨i, h⟩) else none

/-- The content of a face, as a map on the index lists of its reading. -/
def contentMap (K : RecordKit) (r : Record) (node : ℕ) : List ℕ → ℂ := fun l => (nodeValue K r node).f l []

/-- **The trees of the diagram**: of the vertices, and of the stretches. -/
def Record.ctrees (r : Record) (nm : Naming) : List CTree :=
  r.vertexTrees.map (fun v => v.2.toCTree r.program nm) ++
    r.stretches.flatMap fun s => s.2.map fun t => t.2.toCTree r.program nm

theorem readingLegs_flatten (ws : WordProgram) (nm : Naming) :
    ∀ L : List (List RItem), readingLegs ws nm L.flatten = (L.map (readingLegs ws nm)).flatten
  | [] => rfl
  | a :: L => by
    simp only [List.flatten_cons, List.map_cons]
    rw [← readingLegs_flatten ws nm L]
    simp [readingLegs]

mutual
/-- The readout leaves of a tree: key, listed readout, node and depth. -/
def RTree.readoutLeaves : RTree → List (ℕ × ℕ × ℕ × ℕ)
  | .equality cs => cs.readoutLeaves
  | .crossing _ _ _ c => c.readoutLeaves
  | .readout key k p d => [(key, k, p, d)]
  | .corner _ => []

/-- The readout leaves of a forest. -/
def RForest.readoutLeaves : RForest → List (ℕ × ℕ × ℕ × ℕ)
  | .nil => []
  | .cons t rest => t.readoutLeaves ++ rest.readoutLeaves
end

/-- The trees of a record: of the vertices, and of the stretches. -/
def Record.rtrees (r : Record) : List RTree :=
  r.vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd

/-- **A face of an open state is a face of a record**: at every dart `w` of the record's face, with the dart `w'`
before it, the entry of the state (`entry w w'`: the fringe legs of `right w`, then the white corner at `right w'`)
is the list of legs of the items of `w`; its darts are those of the record's face, listed from some dart; its reading
is the record's reading rotated; and its map at the rotated index list is the content, at every index list valid
for the letters `ltr` of the reading. -/
def FaceMatch (K : RecordKit) (r : Record) (nm : Naming) {Dt : Type} {m : ℕ} (e : Dt ≃ Fin m)
    (entry : Dt → Dt → List Item) (ltr : ℕ → Letter) (f : List ℕ × List (List RItem) × ℕ) (ds : List Dt)
    (R : List ℕ → ℂ) (reading : List Item) : Prop :=
  List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) => entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
    ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1 ∧
  ∃ j t, ds = (dartsOf e f.1).rotate j ∧
    reading = ((readingLegs r.program nm (Record.faceReading f)).map Sum.inl).rotate t ∧
    ∀ l : List ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f)).map ltr) l →
      R (l.rotate t) = contentMap K r f.2.2 l

/-- **The trees of the diagram with their sides**: a tree of a vertex with the shore of its root dart, a hanging
tree with its side. -/
def Record.strandTrees (r : Record) (nm : Naming) : List (Bool × CTree) :=
  r.vertexTrees.map (fun v => (r.graph.shore.getD v.1 false, v.2.toCTree r.program nm)) ++
    r.stretches.flatMap fun s => s.2.map fun t => (t.1, t.2.toCTree r.program nm)

theorem Record.ctrees_eq (r : Record) (nm : Naming) : r.ctrees nm = (r.strandTrees nm).map Prod.snd := by
  simp [Record.ctrees, Record.strandTrees, List.map_flatMap, Function.comp_def]

/-- **An open state is the diagram of a record** (proof of Lemma 14.23, with the legs named by `nm`): the darts are
enumerated as those of the dart code, with its rotation, pairing, shores, face colours and the names of the
shaded corners; the trees of the vertices,
in some order, agree with those of the record at their root darts; the fringe on the edge of a dart agrees with the
stretch of the record on it; the first face of the record is the outer face, the only piece of the outer region (or,
for a record without darts, the only face, with no darts and no entries, its content the outer map at no legs, the
state having no piece), and the other faces are, in some order, the inner white faces, each listed from some dart with its reading and map
(`FaceMatch`); the letters of the legs are the letters of the contours of the trees, and those of a readout leaf the letters of
the string of its node; the legs are the legs of the
trees and the corners their corner leaves and the root corners of the vertices. -/
structure Denotes (Kt : OpenKit) (K : RecordKit) (r : Record) (nm : Naming) {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] (st : OState Dt) : Prop where
  dim : K.A.dim = Kt.dim
  darts : ∃ e : Dt ≃ Fin r.graph.count,
    (∀ d, (e (st.S.left d)).val = r.graph.left.getD (e d) 0) ∧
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
      ((∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∨
       (st.pieces = [] ∧ r.graph.count = 0 ∧ inner = [] ∧ outer.1 = [] ∧ outer.2.1 = [] ∧
        st.outerMap [] = contentMap K r outer.2.2 [])) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws
  letters : ∀ t ∈ r.strandTrees nm, ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), st.ltr a.1 = a.2
  readoutWords : ∀ t ∈ r.rtrees, ∀ o ∈ t.readoutLeaves,
    (names nm o.1 readSide 0 (r.program.word o.2.2.1).length).map st.ltr = r.program.word o.2.2.1
  legs : st.legs.Perm ((r.ctrees nm).flatMap CTree.legs)
  corners : st.corners.Perm ((r.ctrees nm).flatMap CTree.leaves ++ st.verts.map fun v => st.cname v.root)

/-- **The faces clause of `Denotes` from a face piece**: the outer face matched by the one face piece of the state. -/
theorem Denotes.faces_of_piece {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (h : ∃ outer inner, r.faces = outer :: inner ∧
      (∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws) :
    ∃ outer inner, r.faces = outer :: inner ∧
      ((∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∨
       (st.pieces = [] ∧ r.graph.count = 0 ∧ inner = [] ∧ outer.1 = [] ∧ outer.2.1 = [] ∧
        st.outerMap [] = contentMap K r outer.2.2 [])) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws := by
  obtain ⟨o, i, h₁, h₂, h₃⟩ := h
  exact ⟨o, i, h₁, .inl h₂, h₃⟩

/-- **The faces clause of `Denotes` for a record with a dart**: the outer face is matched by the one face piece of
the state. -/
theorem Denotes.faces_piece {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
    {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (h : ∃ outer inner, r.faces = outer :: inner ∧
      ((∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∨
       (st.pieces = [] ∧ r.graph.count = 0 ∧ inner = [] ∧ outer.1 = [] ∧ outer.2.1 = [] ∧
        st.outerMap [] = contentMap K r outer.2.2 [])) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws)
    (hc : 0 < r.graph.count) :
    ∃ outer inner, r.faces = outer :: inner ∧
      (∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws := by
  obtain ⟨o, i, h₁, h₂, h₃⟩ := h
  exact ⟨o, i, h₁, h₂.resolve_right fun h' => absurd h'.2.1 (by omega), h₃⟩

/-! ## The normal form -/

/-- **An equality tensor with two legs is removed**: the COPY vertex with one further leg has the value of that leg. -/
theorem toCTree_dropEquality_val (K : StrandKit) (ws : WordProgram) (nm : Naming) (t : RTree) (p : ℕ)
    (κ ℓ : ℕ → ℕ) :
    CTree.val K ((RTree.equality (.cons t .nil)).toCTree ws nm) p κ ℓ = CTree.val K (t.toCTree ws nm) p κ ℓ := by
  simp [RTree.toCTree, RForest.toCForest, CTree.val, CForest.val]

/-- The forest with a forest spliced in after it. -/
def RForest.append : RForest → RForest → RForest
  | .nil, ys => ys
  | .cons t rest, ys => .cons t (rest.append ys)

theorem RForest.toCForest_val_append (K : StrandKit) (ws : WordProgram) (nm : Naming) (p : ℕ) (κ ℓ : ℕ → ℕ) :
    ∀ xs ys : RForest, CForest.val K ((xs.append ys).toCForest ws nm) p κ ℓ =
      CForest.val K (xs.toCForest ws nm) p κ ℓ * CForest.val K (ys.toCForest ws nm) p κ ℓ
  | .nil, ys => by simp [RForest.append, RForest.toCForest, CForest.val]
  | .cons t rest, ys => by
    simp only [RForest.append, RForest.toCForest, CForest.val]
    rw [RForest.toCForest_val_append K ws nm p κ ℓ rest ys]
    ring

/-- **Two equality tensors joined by a leg are merged**: an equality tensor at a further leg of an equality tensor
is spliced into it, at the place of that leg. -/
theorem CForest.val_splice (K : StrandKit) (ws : WordProgram) (nm : Naming) (p : ℕ) (κ ℓ : ℕ → ℕ)
    (xs inner ys : RForest) :
    CForest.val K ((xs.append (inner.append ys)).toCForest ws nm) p κ ℓ =
      CForest.val K ((xs.append (.cons (.equality inner) ys)).toCForest ws nm) p κ ℓ := by
  rw [RForest.toCForest_val_append, RForest.toCForest_val_append, RForest.toCForest_val_append]
  simp only [RForest.toCForest, CForest.val, RTree.toCTree, CTree.val]

/-- The passage through a concatenation, at named legs: two strips one after the other on a leg are one strip
through the concatenated word, inner word first. -/
theorem strip_strip_val (K : StrandKit) (W₁ W₂ : Word) (a₁ b₁ a₂ b₂ : List ℕ) (c : CTree) (p : ℕ) (κ ℓ : ℕ → ℕ)
    (la₂ : a₂.length = W₂.length) (lb₂ : b₂.length = W₂.length) :
    CTree.val K (.strip W₁ a₁ b₁ (.strip W₂ a₂ b₂ c)) p κ ℓ =
      CTree.val K (.strip (W₂ ++ W₁) (a₁ ++ a₂) (b₂ ++ b₁) c) p κ ℓ := by
  simp only [CTree.val, List.map_append, List.reverse_append]
  have e : ∀ k : Fin K.q, wordBlock K.q K.pass (W₂ ++ W₁) p k.val ((a₂.map ℓ).reverse ++ (a₁.map ℓ).reverse)
      (b₂.map ℓ ++ b₁.map ℓ) = ∑ m : Fin K.q, wordBlock K.q K.pass W₂ m.val k.val (a₂.map ℓ).reverse (b₂.map ℓ) *
        wordBlock K.q K.pass W₁ p m.val (a₁.map ℓ).reverse (b₁.map ℓ) := fun k =>
    wordBlock_append K.q K.pass W₁ p _ _ W₂ k.val _ _ k.isLt (by simp [la₂]) (by simp [lb₂])
  simp only [e, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-! ## Absorbing a crossing into a readout leaf -/

/-- **A program whose nodes refer to earlier nodes only.** -/
def Backward (ws : WordProgram) : Prop :=
  ∀ i (h : i < ws.length), match ws[i] with
    | .cat x y => x < i ∧ y < i
    | .dual x => x < i
    | _ => True

theorem nodeAt_append (ws more : WordProgram) {i : ℕ} (h : i < ws.length) :
    nodeAt (ws ++ more) i = nodeAt ws i := by
  simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- **The absorbed crossings do not change when nodes are appended to the program.** -/
theorem peel_append (ws more : WordProgram) (hB : Backward ws) :
    ∀ (d z : ℕ), z < ws.length → peel (ws ++ more) z d = peel ws z d
  | 0, _, _ => rfl
  | d + 1, z, hz => by
    have hzn := hB z hz
    simp only [peel, nodeAt_append ws more hz]
    have hz' : nodeAt ws z = ws[z] := by simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hz]
    rw [hz'] at *
    split
    · next l x hcat =>
      rw [hcat] at hzn
      have hl : l < ws.length := lt_trans hzn.1 hz
      have hx : x < ws.length := lt_trans hzn.2 hz
      rw [nodeAt_append ws more hl]
      have hl' : nodeAt ws l = ws[l] := by simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      have hln := hB l hl
      rw [hl'] at *
      split
      · next y w hcat' =>
        rw [hcat'] at hln
        have hw : w < ws.length := lt_trans hln.2 hl
        rw [WordProgram.word_append ws more hx, peel_append ws more hB d w hw]
      · rfl
    · rfl

/-- The tree of a readout leaf does not change when its legs are shifted and renamed accordingly. -/
theorem readoutC_shift (nm nm' : Naming) (key key' k n : ℕ)
    (h : ∀ j, nm' key' readSide (n + j) = nm key readSide j) :
    ∀ (Xs : List Word) (start len : ℕ), readoutC nm' key' k Xs (n + start) len = readoutC nm key k Xs start len
  | [], start, len => by
    simp only [readoutC, names]
    congr 1
    exact List.map_congr_left fun i _ => by rw [Nat.add_assoc, h]
  | X :: Xs, start, len => by
    simp only [readoutC]
    have e₁ : names nm' key' readSide (n + start) X.length = names nm key readSide start X.length := by
      simp only [names]; exact List.map_congr_left fun i _ => by rw [Nat.add_assoc, h]
    have e₂ : names nm' key' readSide (n + start + (len - X.length)) X.length =
        names nm key readSide (start + (len - X.length)) X.length := by
      simp only [names]; exact List.map_congr_left fun i _ => by
        rw [show n + start + (len - X.length) + i = n + (start + (len - X.length) + i) by omega, h]
    rw [e₁, e₂, show n + start + X.length = n + (start + X.length) by omega,
      readoutC_shift nm nm' key key' k n h Xs (start + X.length)]

/-- **The nodes written when a crossing by the node `p` is absorbed into a readout leaf on the node `z`**: a dual and
two concatenations, the last being the node `X^∨ Z X` of the new readout leaf (`X` the string of the crossing). -/
def absorbNodes (ws : WordProgram) (p z : ℕ) (inv : Bool) : WordProgram :=
  if inv then [.dual p, .cat p z, .cat (ws.length + 1) ws.length]
  else [.dual p, .cat ws.length z, .cat (ws.length + 1) p]

/-- **The naming after a crossing with key `kc` and string of `n` letters is absorbed into the readout leaf with key
`kr` and string of `m` letters**: the new readout leaf `key` reads the near side of the crossing, the string of the
old readout and the far side of the crossing. -/
def absorbNaming (nm : Naming) (key kc kr n m : ℕ) : Naming := fun κ s i =>
  if κ = key ∧ s = readSide then
    (if i < n then nm kc nearSide i else if i < n + m then nm kr readSide (i - n) else nm kc farSide (i - n - m))
  else nm κ s i

/-- A program reads the empty word off its nodes. -/
theorem word_ge (ws : WordProgram) {i : ℕ} (hi : ws.length ≤ i) : ws.word i = [] := by
  unfold WordProgram.word WordProgram.reads
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [WordProgram.length_readsFrom]; simpa using hi)]
  rfl

theorem word_absorbNodes (ws : WordProgram) (p z : ℕ) (inv : Bool) (hp : p < ws.length) (hz : z < ws.length) :
    (ws ++ absorbNodes ws p z inv).word (ws.length + 2) =
      WordNode.dualWord (crossWord ws p inv) ++ ws.word z ++ crossWord ws p inv := by
  have dd : ∀ W : Word, WordNode.dualWord (WordNode.dualWord W) = W := fun W => by
    simp [WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def]
  have three : ∀ n₀ n₁ n₂ : WordNode ℕ ℕ, (ws ++ [n₀, n₁, n₂]).word (ws.length + 2) =
      n₂.read (fun i => if i = ws.length + 1 then n₁.read (fun j => if j = ws.length then n₀.read ws.word
        else ws.word j) else if i = ws.length then n₀.read ws.word else ws.word i) := by
    intro n₀ n₁ n₂
    have l₁ : (ws ++ [n₀]).length = ws.length + 1 := by simp
    have l₂ : ((ws ++ [n₀]) ++ [n₁]).length = ws.length + 2 := by simp
    rw [show ws ++ [n₀, n₁, n₂] = ((ws ++ [n₀]) ++ [n₁]) ++ [n₂] by simp, ← l₂, word_snoc]
    congr 1
    funext i
    split_ifs with h₁ h₂
    · subst h₁; rw [← l₁, word_snoc]; congr 1; funext j
      split_ifs with h₃
      · subst h₃; rw [word_snoc]
      · by_cases hj : j < ws.length
        · rw [WordProgram.word_append _ _ hj]
        · rw [word_ge _ (by simp; omega), word_ge _ (by omega)]
    · subst h₂; rw [WordProgram.word_append _ _ (by simp), word_snoc]
    · by_cases hi : i < ws.length
      · rw [WordProgram.word_append _ _ (by simp; omega), WordProgram.word_append _ _ hi]
      · rw [word_ge _ (by simp; omega), word_ge _ (by omega)]
  cases inv
  · simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte, three, crossWord, WordNode.read]
    simp [show p ≠ ws.length + 1 by omega, show p ≠ ws.length by omega, show z ≠ ws.length by omega,
      List.append_assoc]
  · simp only [absorbNodes, ↓reduceIte, three, crossWord, WordNode.read]
    simp [show p ≠ ws.length + 1 by omega, show p ≠ ws.length by omega, show z ≠ ws.length by omega,
      show z ≠ ws.length + 1 by omega, dd, List.append_assoc]

theorem peel_absorbNodes (ws : WordProgram) (hB : Backward ws) (p z d : ℕ) (inv : Bool) (hp : p < ws.length)
    (hz : z < ws.length) :
    peel (ws ++ absorbNodes ws p z inv) (ws.length + 2) (d + 1) =
      (crossWord ws p inv :: (peel ws z d).1, (peel ws z d).2) := by
  have pz := peel_append ws (absorbNodes ws p z inv) hB d z hz
  have na : ∀ (more : WordProgram) (i : ℕ), nodeAt (ws ++ more) (ws.length + i) = more.getD i .empty := by
    intro more i
    simp [nodeAt, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have w0 : ∀ (n : WordNode ℕ ℕ) (more : WordProgram), (ws ++ n :: more).word ws.length = n.read ws.word := by
    intro n more
    rw [show ws ++ n :: more = (ws ++ [n]) ++ more by simp, WordProgram.word_append _ _ (by simp), word_snoc]
  cases inv
  · simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte] at pz ⊢
    rw [peel, show ws.length + 2 = ws.length + 2 from rfl, na]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [show ws.length + 1 = ws.length + 1 from rfl, na]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [pz, WordProgram.word_append ws _ hp]
    rfl
  · simp only [absorbNodes, ↓reduceIte] at pz ⊢
    rw [peel, na]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [na]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [pz, w0]
    rfl

/-- **The absorbed strings fit the string of a readout leaf** of `len` letters: each takes its letters at both ends
of what the strings before it leave. -/
def Fits : List Word → ℕ → Prop
  | [], _ => True
  | X :: Xs, len => 2 * X.length ≤ len ∧ Fits Xs (len - 2 * X.length)

/-- The tree of a readout leaf reads only the names of its letters `start, …, start + len - 1`. -/
theorem readoutC_shift_lt (nm nm' : Naming) (key key' k n B : ℕ)
    (h : ∀ j, j < B → nm' key' readSide (n + j) = nm key readSide j) :
    ∀ (Xs : List Word) (start len : ℕ), Fits Xs len → start + len ≤ B →
      readoutC nm' key' k Xs (n + start) len = readoutC nm key k Xs start len
  | [], start, len, _, hB => by
    simp only [readoutC, names]
    congr 1
    exact List.map_congr_left fun i hi => by
      rw [Nat.add_assoc, h _ (by simp at hi; omega)]
  | X :: Xs, start, len, hf, hB => by
    obtain ⟨h₁, h₂⟩ := hf
    simp only [readoutC]
    have e₁ : names nm' key' readSide (n + start) X.length = names nm key readSide start X.length := by
      simp only [names]; exact List.map_congr_left fun i hi => by
        rw [Nat.add_assoc, h _ (by simp at hi; omega)]
    have e₂ : names nm' key' readSide (n + start + (len - X.length)) X.length =
        names nm key readSide (start + (len - X.length)) X.length := by
      simp only [names]; exact List.map_congr_left fun i hi => by
        rw [show n + start + (len - X.length) + i = n + (start + (len - X.length) + i) by omega,
          h _ (by simp at hi; omega)]
    rw [e₁, e₂, show n + start + X.length = n + (start + X.length) by omega,
      readoutC_shift_lt nm nm' key key' k n B h Xs (start + X.length) _ h₂ (by omega)]

/-- **A crossing next to a readout leaf is absorbed into it** (proof of Lemma 14.23, `Trees`): with the three new
nodes of the program and the new key `key`, the readout leaf of depth `d + 1` is the same tree of the diagram as the
crossing with the readout leaf below it. -/
theorem absorb_toCTree (ws : WordProgram) (hB : Backward ws) (nm : Naming) (key kc kr k p z d : ℕ) (inv : Bool)
    (hp : p < ws.length) (hz : z < ws.length) (hfit : Fits (peel ws z d).1 (ws.word z).length) :
    (RTree.readout key k (ws.length + 2) (d + 1)).toCTree (ws ++ absorbNodes ws p z inv)
        (absorbNaming nm key kc kr (crossWord ws p inv).length (ws.word z).length) =
      (RTree.crossing kc p inv (RTree.readout kr k z d)).toCTree ws nm := by
  set n := (crossWord ws p inv).length
  set m := (ws.word z).length
  have hl : ((ws ++ absorbNodes ws p z inv).word (ws.length + 2)).length = n + m + n := by
    rw [word_absorbNodes ws p z inv hp hz]
    simp [n, m, WordNode.dualWord]
    omega
  simp only [RTree.toCTree, peel_absorbNodes ws hB p z d inv hp hz, hl, readoutC]
  have e₁ : names (absorbNaming nm key kc kr n m) key readSide 0 n = names nm kc nearSide 0 n := by
    simp only [names]; exact List.map_congr_left fun i hi => by
      simp at hi; simp [absorbNaming, hi]
  have e₂ : names (absorbNaming nm key kc kr n m) key readSide (0 + (n + m + n - n)) n = names nm kc farSide 0 n := by
    simp only [names]; exact List.map_congr_left fun i hi => by
      have h₁ : ¬ (0 + (n + m + n - n) + i < n) := by omega
      have h₂ : ¬ (0 + (n + m + n - n) + i < n + m) := by omega
      simp only [absorbNaming, and_self, if_true, h₁, h₂, if_false]
      congr 1; omega
  have e₃ : readoutC (absorbNaming nm key kc kr n m) key k (peel ws z d).1 (0 + n) (n + m + n - 2 * n) =
      readoutC nm kr k (peel ws z d).1 0 m := by
    rw [show n + m + n - 2 * n = m by omega, show 0 + n = n + 0 by omega]
    refine readoutC_shift_lt nm _ kr key k n m (fun j hj => ?_) _ 0 m hfit (by omega)
    simp [absorbNaming, hj]
  rw [e₁, e₂, e₃]

/-! ## Trees that the operations do not touch -/

mutual
/-- The keys of the crossings and readout leaves of a tree. -/
def RTree.keys : RTree → List ℕ
  | .equality cs => cs.keys
  | .crossing key _ _ c => key :: c.keys
  | .readout key _ _ _ => [key]
  | .corner _ => []

/-- The keys of a forest. -/
def RForest.keys : RForest → List ℕ
  | .nil => []
  | .cons t rest => t.keys ++ rest.keys
end

mutual
/-- Every node of the program that a tree refers to lies below `b`. -/
def RTree.NodesBelow (b : ℕ) : RTree → Prop
  | .equality cs => cs.NodesBelow b
  | .crossing _ p _ c => p < b ∧ c.NodesBelow b
  | .readout _ _ p _ => p < b
  | .corner _ => True

/-- Every node of the program that a forest refers to lies below `b`. -/
def RForest.NodesBelow (b : ℕ) : RForest → Prop
  | .nil => True
  | .cons t rest => t.NodesBelow b ∧ rest.NodesBelow b
end

theorem names_congr (nm nm' : Naming) (key side start len : ℕ) (h : ∀ i, nm' key side i = nm key side i) :
    names nm' key side start len = names nm key side start len := by
  simp only [names]; exact List.map_congr_left fun i _ => h _

theorem readoutC_congr (nm nm' : Naming) (key k : ℕ) (h : ∀ i, nm' key readSide i = nm key readSide i) :
    ∀ (Xs : List Word) (start len : ℕ), readoutC nm' key k Xs start len = readoutC nm key k Xs start len
  | [], start, len => by simp only [readoutC, names_congr nm nm' key readSide start len h]
  | X :: Xs, start, len => by
    simp only [readoutC, names_congr nm nm' key readSide _ _ h, readoutC_congr nm nm' key k h Xs]

mutual
/-- **A tree that an operation does not touch**: its tree of the diagram does not change when nodes are appended to
the program and the legs of other keys are renamed. -/
theorem RTree.toCTree_append (ws more : WordProgram) (hB : Backward ws) (nm nm' : Naming) :
    ∀ t : RTree, t.NodesBelow ws.length → (∀ κ ∈ t.keys, ∀ s i, nm' κ s i = nm κ s i) →
      t.toCTree (ws ++ more) nm' = t.toCTree ws nm
  | .equality cs, hb, hk => by
    simp only [RTree.toCTree, RTree.NodesBelow, RTree.keys] at hb hk ⊢
    rw [RForest.toCForest_append ws more hB nm nm' cs hb hk]
  | .crossing key p inv c, hb, hk => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp] at hb hk
    have hw : crossWord (ws ++ more) p inv = crossWord ws p inv := by
      simp [crossWord, WordProgram.word_append ws more hb.1]
    simp only [RTree.toCTree, hw, names_congr nm nm' key nearSide 0 _ (hk.1 _),
      names_congr nm nm' key farSide 0 _ (hk.1 _), RTree.toCTree_append ws more hB nm nm' c hb.2 hk.2]
  | .readout key k p d, hb, hk => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_singleton, forall_eq] at hb hk
    simp only [RTree.toCTree, peel_append ws more hB d p hb, WordProgram.word_append ws more hb,
      readoutC_congr nm nm' key k (hk readSide)]
  | .corner c, _, _ => rfl

/-- A forest that an operation does not touch. -/
theorem RForest.toCForest_append (ws more : WordProgram) (hB : Backward ws) (nm nm' : Naming) :
    ∀ cs : RForest, cs.NodesBelow ws.length → (∀ κ ∈ cs.keys, ∀ s i, nm' κ s i = nm κ s i) →
      cs.toCForest (ws ++ more) nm' = cs.toCForest ws nm
  | .nil, _, _ => rfl
  | .cons t rest, hb, hk => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append] at hb hk
    simp only [RForest.toCForest, RTree.toCTree_append ws more hB nm nm' t hb.1 (fun κ h => hk κ (Or.inl h)),
      RForest.toCForest_append ws more hB nm nm' rest hb.2 (fun κ h => hk κ (Or.inr h))]
end

/-! ## Merging two crossings on a leg -/

/-- **The naming after two crossings on a leg are merged** into the crossing `key`: its near side is the near side
of the outer crossing `k₁` (of `n₁` letters) followed by that of the inner one `k₂`, its far side the far side of the
inner crossing (of `n₂` letters) followed by that of the outer one. -/
def mergeNaming (nm : Naming) (key k₁ k₂ n₁ n₂ : ℕ) : Naming := fun κ s i =>
  if κ = key ∧ s = nearSide then (if i < n₁ then nm k₁ nearSide i else nm k₂ nearSide (i - n₁))
  else if κ = key ∧ s = farSide then (if i < n₂ then nm k₂ farSide i else nm k₁ farSide (i - n₂))
  else nm κ s i

theorem names_split (nm nm' : Naming) (key k₁ k₂ side a b : ℕ)
    (h : ∀ i, nm' key side i = if i < a then nm k₁ side i else nm k₂ side (i - a)) :
    names nm' key side 0 (a + b) = names nm k₁ side 0 a ++ names nm k₂ side 0 b := by
  apply List.ext_getElem
  · simp [length_names]
  · intro i h₁ _
    simp only [names, List.getElem_map, List.getElem_range, Nat.zero_add, h]
    rw [List.getElem_append]
    by_cases hi : i < a
    · simp [hi]
    · simp [hi]

/-- The node written when two crossings by the nodes `p₁` (outer) and `p₂` (inner) of one orientation are merged: the
concatenation whose string is the inner string followed by the outer one. -/
def mergeNode (p₁ p₂ : ℕ) (inv : Bool) : WordNode ℕ ℕ := if inv then .cat p₁ p₂ else .cat p₂ p₁

theorem length_crossWord (ws : WordProgram) (p : ℕ) (inv : Bool) :
    (crossWord ws p inv).length = (ws.word p).length := by
  cases inv <;> simp [crossWord, WordNode.dualWord]

theorem crossWord_mergeNode (ws : WordProgram) (p₁ p₂ : ℕ) (inv : Bool) (h₁ : p₁ < ws.length)
    (h₂ : p₂ < ws.length) :
    crossWord (ws ++ [mergeNode p₁ p₂ inv]) ws.length inv = crossWord ws p₂ inv ++ crossWord ws p₁ inv := by
  cases inv <;> simp [crossWord, mergeNode, word_snoc, WordNode.read]

/-- **Two crossings that follow each other on a leg are one crossing by the concatenated string** (proof of
Lemma 14.23, `Trees`): with the new node of the program and the new key `key`, the merged crossing has the value of
the two crossings. -/
theorem merge_val (K : StrandKit) (ws : WordProgram) (hB : Backward ws) (nm : Naming) (key k₁ k₂ p₁ p₂ : ℕ)
    (inv : Bool) (c : RTree) (h₁ : p₁ < ws.length) (h₂ : p₂ < ws.length) (hc : c.NodesBelow ws.length)
    (hkey : key ∉ c.keys) (p : ℕ) (κ ℓ : ℕ → ℕ) :
    CTree.val K ((RTree.crossing key ws.length inv c).toCTree (ws ++ [mergeNode p₁ p₂ inv])
        (mergeNaming nm key k₁ k₂ (crossWord ws p₁ inv).length (crossWord ws p₂ inv).length)) p κ ℓ =
      CTree.val K ((RTree.crossing k₁ p₁ inv (.crossing k₂ p₂ inv c)).toCTree ws nm) p κ ℓ := by
  have hcw := crossWord_mergeNode ws p₁ p₂ inv h₁ h₂
  have hc' : c.toCTree (ws ++ [mergeNode p₁ p₂ inv])
      (mergeNaming nm key k₁ k₂ (crossWord ws p₁ inv).length (crossWord ws p₂ inv).length) = c.toCTree ws nm :=
    RTree.toCTree_append ws _ hB nm _ c hc fun κ hκ s i => by
      have : κ ≠ key := fun e => hkey (e ▸ hκ)
      simp [mergeNaming, this]
  simp only [RTree.toCTree, hcw, hc']
  rw [strip_strip_val K _ _ _ _ _ _ _ p κ ℓ (length_names _ _ _ _ _) (length_names _ _ _ _ _)]
  have ea : names (mergeNaming nm key k₁ k₂ (crossWord ws p₁ inv).length (crossWord ws p₂ inv).length) key nearSide 0
      (crossWord ws p₂ inv ++ crossWord ws p₁ inv).length =
      names nm k₁ nearSide 0 (crossWord ws p₁ inv).length ++ names nm k₂ nearSide 0 (crossWord ws p₂ inv).length := by
    rw [List.length_append, Nat.add_comm]
    exact names_split _ _ _ _ _ _ _ _ fun i => by simp [mergeNaming]
  have eb : names (mergeNaming nm key k₁ k₂ (crossWord ws p₁ inv).length (crossWord ws p₂ inv).length) key farSide 0
      (crossWord ws p₂ inv ++ crossWord ws p₁ inv).length =
      names nm k₂ farSide 0 (crossWord ws p₂ inv).length ++ names nm k₁ farSide 0 (crossWord ws p₁ inv).length := by
    rw [List.length_append]
    exact names_split _ _ _ _ _ _ _ _ fun i => by simp [mergeNaming, farSide, nearSide]
  rw [ea, eb]

/-! ## Regroupings keep the diagram -/

theorem CTree.Agrees.refl (Kt : OpenKit) (s : Bool) (t : CTree) : CTree.Agrees Kt s t t :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

theorem CTree.Agrees.trans {Kt : OpenKit} {s : Bool} {t₁ t₂ t₃ : CTree} (h₁ : CTree.Agrees Kt s t₁ t₂)
    (h₂ : CTree.Agrees Kt s t₂ t₃) : CTree.Agrees Kt s t₁ t₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun p hp κ ℓ => (h₁.2.2 p hp κ ℓ).trans (h₂.2.2 p hp κ ℓ)⟩

theorem CTree.Agrees.legs {Kt : OpenKit} {s : Bool} {t t' : CTree} (h : CTree.Agrees Kt s t t') :
    t.legs = t'.legs := by
  rw [CTree.legs_eq_items, CTree.legs_eq_items, h.1]

theorem CTree.Agrees.leaves {Kt : OpenKit} {s : Bool} {t t' : CTree} (h : CTree.Agrees Kt s t t') :
    t.leaves = t'.leaves := by
  rw [CTree.leaves_eq_items, CTree.leaves_eq_items, h.1]

/-- **One tree of a record is a regrouping of another**: they agree, and every tree of the state with the structure of
the first has the structure of the second. -/
def CTree.Regroups (Kt : OpenKit) (s : Bool) (t t' : CTree) : Prop :=
  CTree.Agrees Kt s t t' ∧ ∀ T, CTree.Merged t T → CTree.Merged t' T

theorem CTree.Matches.regroup {Kt : OpenKit} {s : Bool} {T t t' : CTree} (h₁ : CTree.Matches Kt s T t)
    (h₂ : CTree.Regroups Kt s t t') : CTree.Matches Kt s T t' :=
  ⟨h₁.1.trans h₂.1, h₂.2 T.clean h₁.2⟩

/-- **Two records describe the same diagram**: the same drawing; trees of the vertices and of the stretches, at the
same darts and sides, that agree; faces with the same darts, the same legs of their readings and contents of the same
value. Every regrouping (a merge of crossings, an absorption, the writing of a node for consecutive items) leaves a
record that describes the same diagram. -/
structure SameDiagram (Kt : OpenKit) (K : RecordKit) (r : Record) (nm : Naming) (r' : Record) (nm' : Naming) :
    Prop where
  graph : r'.graph = r.graph
  verts : List.Forall₂ (fun (w w' : ℕ × RTree) => w.1 = w'.1 ∧
    CTree.Regroups Kt (r.graph.shore.getD w.1 false) (w.2.toCTree r.program nm) (w'.2.toCTree r'.program nm'))
      r.vertexTrees r'.vertexTrees
  stretches : List.Forall₂ (fun (s s' : ℕ × List (Bool × RTree)) => s.1 = s'.1 ∧
    List.Forall₂ (fun (t t' : Bool × RTree) => t.1 = t'.1 ∧
      CTree.Regroups Kt t.1 (t.2.toCTree r.program nm) (t'.2.toCTree r'.program nm')) s.2 s'.2)
        r.stretches r'.stretches
  faces : List.Forall₂ (fun (f f' : List ℕ × List (List RItem) × ℕ) => f.1 = f'.1 ∧
    List.Forall₂ (fun a b => readingLegs r.program nm a = readingLegs r'.program nm' b) f.2.1 f'.2.1 ∧
    contentMap K r f.2.2 = contentMap K r' f'.2.2) r.faces r'.faces

theorem forall₂_trans {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (h : ∀ a b c, R a b → S b c → T a c) : ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ},
      List.Forall₂ R l₁ l₂ → List.Forall₂ S l₂ l₃ → List.Forall₂ T l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ => .cons (h _ _ _ h₁ h₂) (forall₂_trans h t₁ t₂)

theorem lookup_forall₂ {R : List (Bool × RTree) → List (Bool × RTree) → Prop} (hnil : R [] []) :
    ∀ {l l' : List (ℕ × List (Bool × RTree))}, List.Forall₂ (fun s s' => s.1 = s'.1 ∧ R s.2 s'.2) l l' →
      ∀ d, R ((l.lookup d).getD []) ((l'.lookup d).getD [])
  | [], [], .nil, _ => hnil
  | a :: l, a' :: l', .cons h t, d => by
    obtain ⟨k, v⟩ := a
    obtain ⟨k', v'⟩ := a'
    obtain ⟨rfl, hv⟩ := h
    simp only [List.lookup_cons]
    split
    · exact hv
    · exact lookup_forall₂ hnil t d

theorem forall₂_flatMap {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    (h : ∀ a b, R a b → List.Forall₂ S (f a) (g b)) : ∀ {l : List α} {l' : List β},
      List.Forall₂ R l l' → List.Forall₂ S (l.flatMap f) (l'.flatMap g)
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h₁ t => by
    simp only [List.flatMap_cons]
    exact List.rel_append (h _ _ h₁) (forall₂_flatMap h t)

theorem forall₂_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} : ∀ {l : List α} {l' : List β},
    List.Forall₂ (fun a b => f a = g b) l l' → l.map f = l'.map g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp only [List.map_cons, h, forall₂_map_eq t]

theorem forall₂_swap {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → List.Forall₂ (fun b a => R a b) l' l
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h t => .cons h (forall₂_swap t)

theorem forall₂_flatMap_eq {α β γ : Type} {f : α → List γ} {g : β → List γ} : ∀ {l : List α} {l' : List β},
    List.Forall₂ (fun a b => f a = g b) l l' → l.flatMap f = l'.flatMap g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h t => by simp only [List.flatMap_cons, h, forall₂_flatMap_eq t]

theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β},
    List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | [], [], .nil, _, hb => by simp at hb
  | a :: l, _ :: l', .cons h t, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_exists_left t b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- The trees of the diagram of two records that describe the same diagram agree, one by one, at their sides. -/
theorem SameDiagram.strandTrees {Kt : OpenKit} {K : RecordKit} {r r' : Record} {nm nm' : Naming}
    (h : SameDiagram Kt K r nm r' nm') :
    List.Forall₂ (fun a b => a.1 = b.1 ∧ CTree.Regroups Kt a.1 a.2 b.2) (r.strandTrees nm) (r'.strandTrees nm') := by
  unfold Record.strandTrees
  refine List.rel_append ?_ ?_
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (h.verts.imp fun w w' e => ?_))
    exact ⟨by rw [h.graph, e.1], e.2⟩
  · refine forall₂_flatMap (fun a b hab => ?_) h.stretches
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (hab.2.imp fun _ _ e => e))

/-- **A record that describes the same diagram as a record of an open state is a record of that state**, when the
letters of its readout leaves are those of their strings. -/
theorem Denotes.of_same {Kt : OpenKit} {K : RecordKit} {r r' : Record} {nm nm' : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {st : OState Dt} (hd : Denotes Kt K r nm st) (h : SameDiagram Kt K r nm r' nm')
    (hrw : ∀ t ∈ r'.rtrees, ∀ o ∈ t.readoutLeaves,
      (names nm' o.1 readSide 0 (r'.program.word o.2.2.1).length).map st.ltr = r'.program.word o.2.2.1) :
    Denotes Kt K r' nm' st := by
  have hst := h.strandTrees
  have hc : List.Forall₂ (fun a b => a.legs = b.legs ∧ a.leaves = b.leaves) (r.ctrees nm) (r'.ctrees nm') := by
    rw [Record.ctrees_eq, Record.ctrees_eq]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (hst.imp fun _ _ e => ⟨e.2.1.legs, e.2.1.leaves⟩))
  have hlegs : (r.ctrees nm).flatMap CTree.legs = (r'.ctrees nm').flatMap CTree.legs := by
    exact forall₂_flatMap_eq (hc.imp fun _ _ a => a.1)
  have hleaves : (r.ctrees nm).flatMap CTree.leaves = (r'.ctrees nm').flatMap CTree.leaves := by
    exact forall₂_flatMap_eq (hc.imp fun _ _ a => a.2)
  refine ⟨hd.dim, ?_, ?_, hrw, hlegs ▸ hd.legs, by rw [← hleaves]; exact hd.corners⟩
  · obtain ⟨e, hl, hr, hs, hf, hcn, ⟨vs, hvp, hv⟩, hfr, outer, inner, hfaces, hO, ws, hwp, hw⟩ := hd.darts
    have hF := h.faces
    rw [hfaces] at hF
    obtain ⟨outer', inner', ho', hi', hrf⟩ := List.forall₂_cons_left_iff.mp hF
    have fm : ∀ f f' (ds : List Dt) (R : List ℕ → ℂ) (rd : List Item),
        (f.1 = f'.1 ∧ List.Forall₂ (fun a b => readingLegs r.program nm a = readingLegs r'.program nm' b) f.2.1 f'.2.1 ∧
          contentMap K r f.2.2 = contentMap K r' f'.2.2) →
        FaceMatch K r nm e st.frame.dc.entry st.ltr f ds R rd →
          FaceMatch K r' nm' e st.frame.dc.entry st.ltr f' ds R rd := by
      rintro f f' ds R rd ⟨h₁, h₂, h₃⟩ ⟨hent, j, t, hds, hrd, hR⟩
      have h₂' : readingLegs r.program nm (Record.faceReading f) =
          readingLegs r'.program nm' (Record.faceReading f') := by
        simp only [Record.faceReading, readingLegs_flatten, List.map_reverse]
        rw [forall₂_map_eq h₂]
      refine ⟨?_, j, t, by rw [hds, h₁], by rw [hrd, h₂'], fun l hl => by rw [← h₃, hR l (by rw [h₂']; exact hl)]⟩
      rw [← h₁]
      exact forall₂_trans (fun _ _ _ a b => a.trans (congrArg (List.map Sum.inl) b)) hent h₂
    rw [h.graph]
    refine ⟨e, hl, hr, hs, hf, hcn, ⟨vs, hvp, forall₂_trans (fun v w w' a b => ⟨a.1.trans b.1,
        a.2.regroup (by rw [hs v.root, a.1]; exact b.2)⟩) hv h.verts⟩,
      fun d => forall₂_trans (fun f g g' a b => ⟨a.1.trans b.1, a.2.regroup (by rw [a.1]; exact b.2)⟩) (hfr d)
        (lookup_forall₂ List.Forall₂.nil h.stretches _), outer', inner', hrf, ?_, ws, hwp, ?_⟩
    · rcases hO with ⟨ds₀, hp, hom⟩ | ⟨hp, hc, hi, h₁, h₂, hm⟩
      · exact .inl ⟨ds₀, hp, fm outer outer' _ _ _ ho' hom⟩
      · subst hi
        refine .inr ⟨hp, hc, List.forall₂_nil_left_iff.mp hi', by rw [← ho'.1, h₁], ?_, ?_⟩
        · have := ho'.2.1
          rw [h₂] at this
          exact List.forall₂_nil_left_iff.mp this
        · rw [hm, ho'.2.2]
    · exact forall₂_trans (fun f' f (w : WRec Dt) hff hfw => fm f f' w.ds w.R (st.frame.dc.reading w.ds) hff hfw)
        (forall₂_swap hi') hw
  · intro t' ht' a ha
    obtain ⟨t, ht, htt⟩ := forall₂_exists_left hst t' ht'
    rw [← htt.2.1.legs, ← htt.1, ← htt.2.1.2.1] at ha
    exact hd.letters t ht a ha

/-! ## Expressions and readings under appended nodes -/

/-- Every node of the program that an expression node refers to lies below `b` (the map `φ_ψ` of a detached tree
through the nodes of its tree). -/
def ENode.NodesBelow (b : ℕ) : ENode → Prop
  | .fixed _ s g => (∀ p ∈ s, p < b) ∧ ∀ p ∈ g, p < b
  | .cup p => p < b
  | .placeCup p _ _ => p < b
  | .close _ _ p => p < b
  | .ident p => p < b
  | .fixedMap _ s g => (∀ p ∈ s, p < b) ∧ ∀ p ∈ g, p < b
  | .transport p _ _ => p < b
  | .detached t _ => t.NodesBelow b
  | _ => True

/-- **The kit reads a detached tree through the nodes it refers to**: appending nodes to a program whose nodes refer
backwards does not change the map of a tree whose nodes lie on it. -/
def RecordKit.DetachedLocal (K : RecordKit) : Prop :=
  ∀ (t : RTree) (ws more : WordProgram) (N : ℕ), Backward ws → t.NodesBelow ws.length →
    K.detached t (ws ++ more) N = K.detached t ws N

theorem legWord_append (ws more : WordProgram) (legs : List ℕ) (h : ∀ p ∈ legs, p < ws.length) :
    legWord (ws ++ more) legs = legWord ws legs := by
  simp only [legWord]
  exact List.flatMap_congr fun p hp => WordProgram.word_append ws more (h p hp)

theorem ENode.value_append (K : RecordKit) (hK : K.DetachedLocal) (ws more : WordProgram) (hB : Backward ws)
    (env : ℕ → NVal) (e : ENode) (h : e.NodesBelow ws.length) : e.value K (ws ++ more) env = e.value K ws env := by
  cases e with
  | fixed t s g => simp only [ENode.value, legWord_append ws more s h.1, legWord_append ws more g h.2]
  | cup p => simp only [ENode.value, WordProgram.word_append ws more h]
  | placeCup p a i => simp only [ENode.value, WordProgram.word_append ws more h]
  | close a i p => simp only [ENode.value, WordProgram.word_append ws more h]
  | ident p => simp only [ENode.value, WordProgram.word_append ws more h]
  | fixedMap t s g => simp only [ENode.value, legWord_append ws more s h.1, legWord_append ws more g h.2]
  | transport p w inv => simp only [ENode.value, WordProgram.word_append ws more h]
  | detached t w =>
    simp only [ENode.value]
    exact hK t ws more w hB h
  | _ => rfl

theorem valuesFrom_append (K : RecordKit) (hK : K.DetachedLocal) (ws more : WordProgram) (hB : Backward ws) :
    ∀ (acc : List NVal) (es : List ENode), (∀ e ∈ es, e.NodesBelow ws.length) →
      valuesFrom K (ws ++ more) acc es = valuesFrom K ws acc es
  | _, [], _ => rfl
  | acc, e :: es, h => by
    simp only [valuesFrom]
    rw [ENode.value_append K hK ws more hB _ e (h e (List.mem_cons_self ..))]
    exact valuesFrom_append K hK ws more hB _ es fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- **The contents do not change when nodes are appended to the program.** -/
theorem contentMap_append (K : RecordKit) (hK : K.DetachedLocal) (r : Record) (more : WordProgram)
    (hB : Backward r.program) (h : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) (node : ℕ) :
    contentMap K { r with program := r.program ++ more } node = contentMap K r node := by
  funext l
  simp only [contentMap, nodeValue]
  rw [valuesFrom_append K hK r.program more hB [] r.exprs h]

/-- The legs of an item whose key keeps its names and whose node lies on the program do not change. -/
theorem RItem.legs_append (ws more : WordProgram) (nm nm' : Naming) (it : RItem) (hp : it.node < ws.length)
    (hk : ∀ s i, nm' it.key s i = nm it.key s i) : it.legs (ws ++ more) nm' = it.legs ws nm := by
  simp only [RItem.legs, WordProgram.word_append ws more hp, names_congr nm nm' it.key _ 0 _ (hk _)]

/-- **The items of two merged crossings**: the two near sides, outer first, become the near side of the new crossing,
and the two far sides, inner first, its far side. -/
theorem legs_mergeItems (ws : WordProgram) (nm : Naming) (key k₁ k₂ p₁ p₂ : ℕ) (inv : Bool)
    (h₁ : p₁ < ws.length) (h₂ : p₂ < ws.length) :
    let nm' := mergeNaming nm key k₁ k₂ (crossWord ws p₁ inv).length (crossWord ws p₂ inv).length
    let ws' := ws ++ [mergeNode p₁ p₂ inv]
    (RItem.legs ws' nm' ⟨key, some false, ws.length⟩ =
        RItem.legs ws nm ⟨k₁, some false, p₁⟩ ++ RItem.legs ws nm ⟨k₂, some false, p₂⟩) ∧
      (RItem.legs ws' nm' ⟨key, some true, ws.length⟩ =
        RItem.legs ws nm ⟨k₂, some true, p₂⟩ ++ RItem.legs ws nm ⟨k₁, some true, p₁⟩) := by
  intro nm' ws'
  have hlen : (ws'.word ws.length).length = (ws.word p₂).length + (ws.word p₁).length := by
    rw [← length_crossWord ws' ws.length inv, crossWord_mergeNode ws p₁ p₂ inv h₁ h₂, List.length_append,
      length_crossWord, length_crossWord]
  constructor
  · simp only [RItem.legs, RItem.sideCode, hlen]
    rw [Nat.add_comm]
    refine names_split _ _ _ _ _ _ _ _ fun i => ?_
    simp [nm', mergeNaming, length_crossWord]
  · simp only [RItem.legs, RItem.sideCode, hlen]
    refine names_split _ _ _ _ _ _ _ _ fun i => ?_
    simp [nm', mergeNaming, length_crossWord, farSide, nearSide]

end SymPlGH.Paper.Section14Record
