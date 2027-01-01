module

public import SymPlGH.Decision.Even.Open.State
public import SymPlGH.Even.Direct.Skeleton
public import SymPlGH.Evaluation.SortedRoots

/-!
# The description of a diagram (Lemma 14.23) and the scale (Lemma 14.38): definitions and statements

The proof of Lemma 14.23 stores a diagram in four records, and bounds each of them after every move:

* the **trees** of the vertices and the hanging trees of the stretches, made of nodes (`RTree`): equality tensors,
  crossings by a node of the program, readout leaves on a node of the program, corner leaves;
* the **readings** of the unshaded faces, lists of items (`RItem`): one side of a crossing, or a readout leaf, each
  with the node of the program that gives its string;
* the **program** of the strings, whose nodes are leaves, concatenations and duals (`WordProgram`; a leaf is one
  auxiliary wire, two wires of one wire type being two leaves);
* the **expressions** of the contents (`ENode`), whose nodes are boxes and operations on earlier nodes, with legs at
  the items, and whose maps of the system are nodes as well.

`Record` bundles them with the remaining graph (a dart code) and the exponent `q`. `Record.treeNodes`,
`Record.programNodes` and `Record.exprNodes` are the three counts of Lemma 14.23. A record is closed when the remaining
graph is empty and the plane is one unshaded face with an empty reading; its value `Record.closedValue` is the value
of the expression of that face, a box on the empty string.

The values of the nodes are read through a `RecordKit`: the alphabet of the wires (dimensions and the fixed tensors of
the entrance, the base vectors, the listed readouts and the maps `R`, `R*` and `β` of single wires), the fixed scalars
that the expansion takes out (the constants `c_N` of (B2) and the scalars of the maps `φ_ψ` of Lemma 14.22), the maps
`β` of a string past a displacement wire, and the maps `φ_ψ` of the detached trees.

`Lemma14_17` is the printed statement, for an even datum of finite raw type; `Lemma14_24Exponents` is the first half
of Lemma 14.38 (the second half reads the table of Lemma 14.34 at the closed diagram).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped BigOperators

/-! ## Trees -/

mutual
/-- **A node of a tree of one side**, with its subtree: an equality tensor with its further legs in order round it, a
crossing of the leg by the string of a node of the program (by the passage of the colour, or by its inverse), a
readout leaf (the listed readout `k` with `depth` absorbed crossings, on the string of a node of the program, which is
then `X^∨ Z X` for the string `X` of the last absorbed crossing and the string `Z` of the readout before it), or a
corner leaf (the name of its corner). Crossings and readout leaves carry the key by which the items of the readings
name them. -/
inductive RTree
  | equality (children : RForest)
  | crossing (key node : ℕ) (inverse : Bool) (child : RTree)
  | readout (key k node depth : ℕ)
  | corner (c : ℕ)

/-- The further legs of an equality tensor, in order round it. -/
inductive RForest
  | nil
  | cons (t : RTree) (rest : RForest)
end

mutual
/-- The number of nodes of a tree. -/
def RTree.nodes : RTree → ℕ
  | .equality cs => 1 + cs.nodes
  | .crossing _ _ _ c => 1 + c.nodes
  | .readout _ _ _ _ => 1
  | .corner _ => 1

/-- The number of nodes of a forest. -/
def RForest.nodes : RForest → ℕ
  | .nil => 0
  | .cons t rest => t.nodes + rest.nodes
end

mutual
/-- The leaves of a tree: its readout leaves and its corner leaves. -/
def RTree.leaves : RTree → ℕ
  | .equality cs => cs.leaves
  | .crossing _ _ _ c => c.leaves
  | .readout _ _ _ _ => 1
  | .corner _ => 1

/-- The leaves of a forest. -/
def RForest.leaves : RForest → ℕ
  | .nil => 0
  | .cons t rest => t.leaves + rest.leaves
end

/-- The number of trees of a forest. -/
def RForest.length : RForest → ℕ
  | .nil => 0
  | .cons _ rest => rest.length + 1

/-- The root of a tree is not an equality tensor. -/
def RTree.NotEquality : RTree → Prop
  | .equality _ => False
  | _ => True

/-- The root of a tree is neither a crossing nor a readout leaf. -/
def RTree.NotCrossingOrReadout : RTree → Prop
  | .crossing _ _ _ _ => False
  | .readout _ _ _ _ => False
  | _ => True

/-- No tree of a forest has an equality tensor at its root. -/
def RForest.NoEquality : RForest → Prop
  | .nil => True
  | .cons t rest => t.NotEquality ∧ rest.NoEquality

mutual
/-- **The normal form of a tree** (proof of Lemma 14.23, `Trees`), seen from the leg above the node: an equality
tensor has at least two further legs, and none of them ends at once in an equality tensor; two crossings never follow
each other on a leg; a crossing is never next to a readout leaf. -/
def RTree.Normal : RTree → Prop
  | .equality cs => 2 ≤ cs.length ∧ cs.NoEquality ∧ cs.Normal
  | .crossing _ _ _ c => c.NotCrossingOrReadout ∧ c.Normal
  | .readout _ _ _ _ => True
  | .corner _ => True

/-- Every tree of a forest is in normal form. -/
def RForest.Normal : RForest → Prop
  | .nil => True
  | .cons t rest => t.Normal ∧ rest.Normal
end

/-- **The normal form of the tree of a vertex**: a tree in normal form, or the equality tensor with no further leg
(at a vertex whose only shaded corner is its root). -/
def RTree.VertexNormal (t : RTree) : Prop := t.Normal ∨ t = .equality .nil

/-- The tree is the equality tensor with no further leg. -/
def RTree.isEmptyEquality : RTree → Bool
  | .equality .nil => true
  | _ => false

/-! ## Items, the drawing and the record -/

/-- **An item of a reading**: one side of a crossing (`side = some false` the near side, `some true` the far side), or
a readout leaf (`side = none`), named by `key`, with the node of the program that gives its string. -/
structure RItem where
  key : ℕ
  side : Option Bool
  node : ℕ

/-- **The remaining graph as a dart code**: `count` darts; `left` the rotation at the vertices and `right` the pairing
of the two darts of an edge, as lists of images; `shore` the side of the vertex of each dart and `shaded` the colour
of the face of each dart in the chessboard colouring; `cornerNames` the name of the corner at each dart (the corner
leaf of a shaded corner in the trees is read through it). -/
structure DartCode where
  count : ℕ
  left : List ℕ
  right : List ℕ
  shore : List Bool
  shaded : List Bool
  cornerNames : List ℕ := []

/-- **A node of an expression**. Vectors on strings: a fixed tensor of the kit at the strings of the given program
nodes (a box of the entrance, a base vector, a listed readout read as a vector); the cup of a node of the program; the
juxtaposition of two nodes; the placing of the cup of a node of the program beside a node, at a leg; the rotation of
a node by its first `k` letters; the closing of a node, at letter `i`, of the string of a node `p` of the
program against its dual, which follows it; a map applied to a node; a fixed
scalar of the kit times a node. Maps of the system: a fixed map of the kit between the strings of the given program
nodes (`R`, `R*`, a map `β` of a single wire); the map `β` of the string of a node of the program past a displacement
wire, or its inverse; the map `φ_ψ` of a detached tree on a displacement wire; the tensor product and the composition
of two maps; a map with its first `k` input legs bent to the output by the pairing; the identity on the string of a
node of the program; the map of a rotated base-vector form (the snake of the map `j` of the form with its first `k`
output letters bent round, the base vectors carried past them by the transports `tR` and `tL`). -/
inductive ENode
  | fixed (t : ℕ) (source target : List ℕ)
  | cup (p : ℕ)
  | juxt (a b : ℕ)
  | placeCup (p a i : ℕ)
  | rotate (a k : ℕ)
  | close (a i p : ℕ)
  | apply (m a : ℕ)
  | scalar (c a : ℕ)
  | fixedMap (t : ℕ) (source target : List ℕ)
  | transport (p wire : ℕ) (inverse : Bool)
  | detached (tree : RTree) (wire : ℕ)
  | mtensor (a b : ℕ)
  | mcomp (a b : ℕ)
  | bend (a k : ℕ)
  | ident (p : ℕ)
  | rotMap (tR tL j k : ℕ)

/-- **The base-vector form stored with a node** (proof of Lemma 14.23, `Boxes`): the node, the displacement wires of
the right and of the left side (either may be absent) and the node of its map of the system. -/
structure BVForm where
  node : ℕ
  right : Option ℕ
  left : Option ℕ
  map : ℕ

/-- **The description of a diagram** (proof of Lemma 14.23): the drawing of the remaining graph; the tree of every
vertex with its root dart; the stretch on every edge of a shaded face, a list of hanging trees with their sides; the
reading of every unshaded face with its darts and the node of its content; the program; the expressions with their
base-vector forms; and the exponent `q`. The reading of a face is stored dart by dart: one list of items for each
dart of the face, in the order of its darts (the ends of the stretch on the edge of the dart, then those of the sector
where the walk turned before it); the reading runs against the walk (`Record.faceReading`). -/
structure Record where
  graph : DartCode
  vertexTrees : List (ℕ × RTree)
  stretches : List (ℕ × List (Bool × RTree))
  faces : List (List ℕ × List (List RItem) × ℕ)
  program : WordProgram
  exprs : List ENode
  forms : List BVForm
  q : ℕ

/-- **The reading of a face**: the items of its darts against the walk, the last dart first. -/
def Record.faceReading (f : List ℕ × List (List RItem) × ℕ) : List RItem := f.2.1.reverse.flatten

namespace Record

variable (r : Record)

/-- **The nodes of the trees**: the trees of the vertices and the hanging trees of the stretches. -/
def treeNodes : ℕ :=
  (r.vertexTrees.map fun v => v.2.nodes).sum + (r.stretches.map fun s => (s.2.map fun t => t.2.nodes).sum).sum

/-- **The nodes of the program.** -/
def programNodes : ℕ := r.program.length

/-- **The nodes of the expressions.** -/
def exprNodes : ℕ := r.exprs.length

/-- **The items of the readings.** -/
def items : ℕ := (r.faces.map fun f => f.2.1.flatten.length).sum

/-- **Every tree of the record is in normal form**; a tree of a vertex may also be the equality tensor with no further
leg (`RTree.VertexNormal`). -/
def TreesNormal : Prop :=
  (∀ v ∈ r.vertexTrees, v.2.VertexNormal) ∧ ∀ s ∈ r.stretches, ∀ t ∈ s.2, t.2.Normal

/-- **A closed record**: the remaining graph is empty, no tree is left, and the plane is one unshaded face with an
empty reading; `root` is the node of its content. -/
def IsClosed (root : ℕ) : Prop :=
  r.graph.count = 0 ∧ r.vertexTrees = [] ∧ r.stretches = [] ∧ r.faces = [([], [], root)]

end Record

/-! ## The values of the nodes -/

/-- **A value of a node**: its input and output strings, as words, and its entries at index lists of the output and
of the input. A vector is a value with the empty input. -/
structure NVal where
  src : Word
  tgt : Word
  f : List ℕ → List ℕ → ℂ

/-- **The kit of the values** of a wire system with base vectors: the alphabet of the wires (the dimensions and the
fixed tensors between words), the fixed scalars, the map `β` of a string past a displacement wire (and its inverse),
the map `φ_ψ` of a detached tree, read on the program (its crossings and readouts are nodes of it), and a bound
`arity` on the letters at which a fixed tensor stands; `base N` is the base vector of the displacement wire `N`,
on its string; `wire N` is the letter of the displacement wire `N`, and `bank s` the letters of the bank of the right (`true`) and
the left (`false`) side; `gen` the generated maps of the system (between two words). -/
structure RecordKit where
  A : Alphabet ℂ
  const : ℕ → ℂ
  transport : Word → ℕ → Bool → NVal
  detached : RTree → WordProgram → ℕ → NVal
  arity : ℕ
  base : ℕ → NVal
  wire : ℕ → Letter
  bank : Bool → Letter → Prop
  gen : Word → Word → (List ℕ → List ℕ → ℂ) → Prop

namespace NVal

/-- The value `1` on the empty strings. -/
def unit : NVal := ⟨[], [], fun o i => if o = [] ∧ i = [] then 1 else 0⟩

/-- The cup of a word. -/
def cupOf (W : Word) : NVal :=
  ⟨[], W ++ SymPlGH.NativeOwner.WordNode.dualWord W, fun o i => if i = [] ∧ o.drop W.length = (o.take W.length).reverse then 1 else 0⟩

/-- The tensor product. -/
def tensor (x y : NVal) : NVal :=
  ⟨x.src ++ y.src, x.tgt ++ y.tgt, fun o i =>
    x.f (o.take x.tgt.length) (i.take x.src.length) * y.f (o.drop x.tgt.length) (i.drop x.src.length)⟩

/-- The composition `y ∘ x` (zero where the middle words differ). -/
def comp (dim : ℕ → ℕ) (x y : NVal) : NVal :=
  ⟨x.src, y.tgt, fun o i => if x.tgt = y.src then sumOver dim x.tgt (fun m => y.f o m * x.f m i) else 0⟩

/-- A scalar multiple. -/
def smul (c : ℂ) (x : NVal) : NVal := ⟨x.src, x.tgt, fun o i => c * x.f o i⟩

/-- The rotation of the output by its first `n` letters: from `Y Y'` to `Y' Y`. -/
def rotateOut (n : ℕ) (x : NVal) : NVal :=
  ⟨x.src, x.tgt.drop n ++ x.tgt.take n, fun o i =>
    x.f (o.drop (x.tgt.length - n) ++ o.take (x.tgt.length - n)) i⟩

/-- The insertion of a value with the empty input into the output of another at letter position `n`. -/
def insertOut (n : ℕ) (c x : NVal) : NVal :=
  ⟨x.src, x.tgt.take n ++ c.tgt ++ x.tgt.drop n, fun o i =>
    c.f ((o.drop n).take c.tgt.length) [] * x.f (o.take n ++ o.drop (n + c.tgt.length)) i⟩

/-- The closing of the output at letter position `n` against the next `m` letters, by the pairing. -/
def closeOut (dim : ℕ → ℕ) (n m : ℕ) (x : NVal) : NVal :=
  ⟨x.src, x.tgt.take n ++ x.tgt.drop (n + 2 * m), fun o i =>
    sumOver dim ((x.tgt.drop n).take m) fun u => x.f (o.take n ++ u ++ u.reverse ++ o.drop n) i⟩

/-- The bending of the first `n` input letters to the front of the output. -/
def bendIn (n : ℕ) (x : NVal) : NVal :=
  ⟨x.src.drop n, SymPlGH.NativeOwner.WordNode.dualWord (x.src.take n) ++ x.tgt, fun o i =>
    x.f (o.drop n) ((o.take n).reverse ++ i)⟩

end NVal

/-- The word of a list of nodes of the program. -/
def legWord (ws : WordProgram) (legs : List ℕ) : Word := legs.flatMap ws.word

/-- The value of one node, given the values of the earlier nodes. -/
def ENode.value (K : RecordKit) (ws : WordProgram) (env : ℕ → NVal) : ENode → NVal
  | .fixed t s g => ⟨legWord ws s, legWord ws g, K.A.coupon t (legWord ws s) (legWord ws g)⟩
  | .cup p => NVal.cupOf (ws.word p)
  | .juxt a b => (env a).tensor (env b)
  | .placeCup p a i => NVal.insertOut i (NVal.cupOf (ws.word p)) (env a)
  | .rotate a k => NVal.rotateOut k (env a)
  | .close a i p => NVal.closeOut K.A.dim i (ws.word p).length (env a)
  | .apply m a => NVal.comp K.A.dim (env a) (env m)
  | .scalar c a => NVal.smul (K.const c) (env a)
  | .fixedMap t s g => ⟨legWord ws s, legWord ws g, K.A.coupon t (legWord ws s) (legWord ws g)⟩
  | .transport p w inv => K.transport (ws.word p) w inv
  | .detached t w => K.detached t ws w
  | .mtensor a b => (env a).tensor (env b)
  | .mcomp a b => NVal.comp K.A.dim (env a) (env b)
  | .bend a k => NVal.bendIn k (env a)
  | .ident p => ⟨ws.word p, ws.word p, fun o i => if o = i then 1 else 0⟩
  | .rotMap tR tL j k =>
      let TR := env tR
      let TL := env tL
      let J := env j
      let Q := TR.tgt.take k
      let AR' := TR.src.take (TR.src.length - k)
      let AL := TL.tgt.drop k
      let G := NVal.comp K.A.dim ((⟨AR', AR', fun o i => if o = i then 1 else 0⟩ : NVal).tensor TL)
        (TR.tensor ⟨AL, AL, fun o i => if o = i then 1 else 0⟩)
      let U' := G.src.take (G.src.length - k)
      let R := J.tgt.drop k
      ⟨U', R ++ SymPlGH.NativeOwner.WordNode.dualWord Q, fun o b' => sumOver K.A.dim Q (fun z =>
        sumOver K.A.dim J.src (fun u =>
          G.f (z ++ u) (b' ++ (o.drop R.length).reverse) * J.f (z.reverse ++ o.take R.length) u))⟩

/-- The values of all nodes of an expression list, written after the values of an earlier prefix. -/
def valuesFrom (K : RecordKit) (ws : WordProgram) : List NVal → List ENode → List NVal
  | acc, [] => acc
  | acc, e :: rest => valuesFrom K ws (acc ++ [e.value K ws fun j => acc.getD j NVal.unit]) rest

/-- **The value of the node at an address** (the unit off the list). -/
def nodeValue (K : RecordKit) (r : Record) (i : ℕ) : NVal := (valuesFrom K r.program [] r.exprs).getD i NVal.unit

/-- **The value `Z(D)` of a closed record**: the content of the plane, a box on the empty string. -/
def Record.closedValue (K : RecordKit) (r : Record) (root : ℕ) : ℂ := (nodeValue K r root).f [] []

/-- The nodes of an expression that a node refers to. -/
def ENode.refs : ENode → List ℕ
  | .juxt a b => [a, b]
  | .mtensor a b => [a, b]
  | .mcomp a b => [a, b]
  | .apply m a => [a, m]
  | .placeCup _ a _ => [a]
  | .rotate a _ => [a]
  | .close a _ _ => [a]
  | .scalar _ a => [a]
  | .bend a _ => [a]
  | .rotMap tR tL j _ => [tR, tL, j]
  | _ => []

/-- The nodes of the expressions below a node (the node itself first), within `fuel` steps. -/
def Record.below (r : Record) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, i => i :: ((r.exprs.getD i (.cup 0)).refs.flatMap (r.below fuel))

/-- **The fixed scalars of a record** (the expansion of Section 14.10): the exponents, over the list of the fixed
scalars of the kit, of the scalars that are taken out of the diagram, one for every node `scalar c a` below the
content of its first face (the plane, at a closed record). -/
def Record.scalarExponents (r : Record) (c : ℕ) : ℕ :=
  ((r.below (r.exprs.length + 1) (r.faces.headD ([], [], 0)).2.2).filter fun i =>
    match r.exprs.getD i (.cup 0) with | .scalar c' _ => decide (c' = c) | _ => false).length

/-- **The scalar `c₊`** of a record over the first `m` fixed scalars of the kit. -/
def Record.cplus (K : RecordKit) (r : Record) (m : ℕ) : ℂ :=
  ∏ c ∈ Finset.range m, K.const c ^ r.scalarExponents c

/-! ## The instance -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)

/-- The number of vertices `|V|` of an instance. -/
def vertices (x : Input D) : ℕ := x.val.val.val.val.graph.val.leftVertices + x.val.val.val.val.graph.val.rightVertices

/-- The number of edges `|E|` of an instance. -/
def edges (x : Input D) : ℕ := x.val.val.val.val.graph.val.edges.length

/-- `|G| = |V| + |E|`. -/
def gsize (x : Input D) : ℕ := vertices D x + edges D x

/-- The value `Z_W(G,w)` of an instance, in `ℂ`. -/
def value (x : Input D) : ℂ :=
  D.presentation.field.complexEmbedding (fieldedValue D.presentation x.val.val.val.val)

/-- **The run of Lemma 14.23 on an instance**: the record after the entrance and after every move (each move followed
by the replacement of the detached trees), the number of moves made, and the outcome: `none` for the value `0`, or
the closed record with the node of its content. -/
structure RecordRun where
  records : List Record
  moves : ℕ
  outcome : Option (Record × ℕ)

/-- **The bounds of Lemma 14.23 on one record**: fewer than `8|G|` tree nodes, at most `42|G|²` program nodes and
at most `160|G|²` expression nodes. -/
def Bounded (g : ℕ) (r : Record) : Prop :=
  r.treeNodes < 8 * g ∧ r.programNodes ≤ 42 * g ^ 2 ∧ r.exprNodes ≤ 160 * g ^ 2

end Instance

/-- **Lemma 14.23 (the closed diagram)**, for an even datum of finite raw type with the matrix `W` of the datum and
`n` colours, and a kit of the wire system of Lemma 14.13 at `W`: for every instance `(G,w)` the `|E|/2` moves of
Lemma 14.5, each followed by the replacement of the detached trees, produce either the value `0` or a closed diagram
`D` and an integer `q` with `0 ≤ q ≤ |E|/2` and `Z_W(G,w) = n^q Z(D)`; every record of the run (after the entrance
and after each move) has trees in normal form with fewer than `8|G|` nodes, a program of at most `42|G|²` nodes and
expressions of at most `160|G|²` nodes; and the run is computed in polynomial time, its records with their bits
bounded by a polynomial in the size of the input. -/
def Lemma14_17 : Prop :=
  ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period),
    FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
    ∃ (K : RecordKit) (run : Input D → RecordRun) (recordBits : BitEncoding Record),
      (∀ x, (run x).moves ≤ edges D x / 2 ∧ (run x).records.length = (run x).moves + 1 ∧
        ∀ r ∈ (run x).records, r.TreesNormal ∧ Bounded (gsize D x) r) ∧
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        (run x).moves = edges D x / 2 ∧ r.IsClosed root ∧ r.q ≤ edges D x / 2 ∧
          value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      ∃ program : Program (Input D) (List Record) (InputBits D) (listBitEncoding recordBits),
        ∀ x, program.run x = (run x).records

/-- **Lemma 14.38 (Scale), first half**: in the setting of Lemma 14.23, the scalar `n^q c₊` of the closed record is
computed in polynomial time as exponents over the fixed finite list of scalars `n, a₁, …, a_m` of the kit. -/
def Lemma14_24Exponents : Prop :=
  ∀ {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
    (C : FramedCyclicPresentation D period),
    FramedCyclicPresentation.IsEvenDatum D period → C.HasFiniteRawType → D.ConjugationRoots →
    ∃ (K : RecordKit) (m : ℕ) (run : Input D → RecordRun),
      (∀ x, (run x).outcome = none → value D x = 0) ∧
      (∀ x r root, (run x).outcome = some (r, root) →
        r.IsClosed root ∧ value D x = (n : ℂ) ^ r.q * r.closedValue K root) ∧
      ∃ program : Program (Input D) (Option (ℕ × List ℕ)) (InputBits D)
          (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))),
        ∀ x, program.run x = (run x).outcome.map fun o => (o.1.q, (List.range m).map o.1.scalarExponents)

end SymPlGH.Paper.Section14Record
