module

public import SymPlGH.Paper.Section14RecordEntranceDarts

/-!
# The record of the diagram of `G` (Lemma 14.21)

The record `entrance` of the diagram `D₀` of Lemma 14.21, and its counts.

* **The drawing**: the dart code of the plane map of `G` (`dartCode`).
* **The trees**: at a vertex `v` of half-degree `m` with the shaded darts `b₁, …, b_m` in the order of the inverse
  rotation, one equality tensor with a leg to each corner `b₂, …, b_m`, crossed by the class wire that the split box
  of the next sector sends across it (the inverse passage), and one further leg that ends in the readout `k_f` of the
  weight `f` of `v`; the tree stands at the root corner `b₁` (the corner from the dart before `b₁` in the rotation to
  `b₁`) and has no leaf for it. For `m = 1` the equality tensor has one further leg and the normal form is the readout
  leaf alone.
* **The program**: every auxiliary wire is a leaf of its own. At a vertex of half-degree `m`: one leaf for the string
  of the readout, one for each class wire that crosses the leg of a corner, one for the class wire `W_{s,m}` that
  joins the box `w_f` to the split box of the last corner, and one for each class wire `W_{s,1}` that a split box
  `split_{k+1}` (`1 ≤ k < m`) keeps in its sector and that is closed against a box `ed`, with the duals of all but the
  readout, and for `m ≥ 2` a second dual of the leaf of the class wire of the first corner, the incidence leg of the
  first sector: `3` nodes for `m = 1` and `4m` for `m ≥ 2`, so `4|E| - |V| + |V₂|` nodes in all, `|V₂|` the number of
  vertices of half-degree at least two. The wire `W_{s,1}` of the first corner is the class wire
  that crosses the leg of the second corner (for `m = 1`, the wire `W_{s,1} = W_{s,m}` of the box `w_f`).
* **The readings**: an unshaded face is listed along its face walk from its least dart of the left shore, with the
  items of each dart; the reading runs against the walk (`Record.faceReading`). In the unshaded sector after the
  shaded dart `b_i` it reads the far side of the crossing on the leg of `b_i`, the readout (in the last sector), and
  the near side of the crossing on the leg of `b_{i+1}`.
* **The expressions**: the sector of a corner is built from the boxes of the entrance (`sectorTree`): the box `w_f`
  of the weight at a vertex of half-degree one; the cup of `W_{s,1}` at the first corner; the split box of the corner
  at a middle corner; and the split box of the last corner closed against `w_f` on `W_{s,m}`. Each sector has its
  incidence leg first: the dual of the leaf of its own wire `W_{s,1}` (`keepDual`). Consecutive sectors of an
  unshaded face at the two ends of the edge of an unshaded dart of the left shore are joined by the box `ed` of that
  edge on the leaves of the two wires (`keepNode`), the two incidence legs closed against its legs, the sector of the
  right shore first (`pairTree`); the content of the face is the juxtaposition of these pairs in the order of the
  reading (`faceTree`).
* **The scalars**: the fixed scalars taken out at the entrance (one for the weight of every vertex, one for each of the
  `|E|/2` boxes of the edges) multiply the content of the outer face (`entranceScalars`).
* **The forms**: the content of every face is its own map applied to no base vector (a form with no displacement
  wire).
* **The exponent** `q = |E|/2`: one for each shaded dart of the left shore (`leftShaded_dartCode`).

We prove the counts of Lemma 14.23 at the entrance: the trees are in normal form with fewer than `8|G|` nodes (in fact
at most `2|E| + |V|`), the program has `4|E| - |V|` nodes, and the expressions at most `11|G|` nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source
open scoped BigOperators

/-- **The codes of the kit used at the entrance**: the listed readout `k_f` of a weight `f` and the wire type of
its string; the wire type of the class wire that crosses the leg of the `j`-th corner of a vertex of the shore `s` and
half-degree `m`;
the boxes of the entrance: the box `w_f` of a weight, the split box `split_j` of the `j`-th corner of a vertex of
the shore `s` and the box `ed` of an edge; and the fixed scalars taken out at the entrance, one for the weight of
every vertex and one for every box of an edge. -/
structure EntranceCodes where
  readout : ℕ → ℕ
  readoutWire : ℕ → ℕ
  classWire : Bool → ℕ → ℕ → ℕ
  wbox : ℕ → ℕ
  split : Bool → ℕ → ℕ
  edgeBox : ℕ
  vscalar : ℕ → ℕ
  escalar : ℕ

/-- **The class wires `W_{s,1}`**: the class wire that crosses the leg of the second corner of a vertex of any
half-degree is the class wire `W_{s,1}`. -/
def EntranceClassWires (C : EntranceCodes) : Prop := ∀ (s : Bool) (m : ℕ), C.classWire s m 1 = C.classWire s 1 1

/-! ## Forests from lists -/

/-- The forest of a list of trees. -/
def RForest.ofList : List RTree → RForest
  | [] => .nil
  | t :: ts => .cons t (RForest.ofList ts)

theorem RForest.length_ofList : ∀ ts : List RTree, (RForest.ofList ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [RForest.ofList, RForest.length, RForest.length_ofList ts]

theorem RForest.nodes_ofList : ∀ ts : List RTree, (RForest.ofList ts).nodes = (ts.map RTree.nodes).sum
  | [] => rfl
  | t :: ts => by simp [RForest.ofList, RForest.nodes, RForest.nodes_ofList ts]

theorem RForest.noEquality_ofList : ∀ ts : List RTree, (∀ t ∈ ts, t.NotEquality) → (RForest.ofList ts).NoEquality
  | [] => fun _ => trivial
  | t :: ts => fun h => ⟨h t (by simp), RForest.noEquality_ofList ts fun u hu => h u (by simp [hu])⟩

theorem RForest.normal_ofList : ∀ ts : List RTree, (∀ t ∈ ts, t.Normal) → (RForest.ofList ts).Normal
  | [] => fun _ => trivial
  | t :: ts => fun h => ⟨h t (by simp), RForest.normal_ofList ts fun u hu => h u (by simp [hu])⟩

/-! ## The tree and the program of one vertex -/

/-- **The tree of a vertex** whose program nodes start at `o`, with the listed readout `k` and the shaded darts `bs`
in the order of the inverse rotation: the crossing on the leg of the corner `bs[j]` (`j ≥ 1`) has key and node `o + j`
and its corner leaf the name `bs[j] + 2` (the names `0` and `1` are kept for the marks); the readout leaf has key and
node `o`. -/
def siteTree (o k : ℕ) (bs : List ℕ) : RTree :=
  match bs with
  | [] => .readout o k o 0
  | [_] => .readout o k o 0
  | _ :: c :: cs => .equality (RForest.ofList
      (((c :: cs).zipIdx 1).map (fun p => RTree.crossing (o + p.2) (o + p.2) true (.corner (p.1 + 2))) ++
        [.readout o k o 0]))

theorem siteTree_normal (o k : ℕ) (bs : List ℕ) : (siteTree o k bs).Normal := by
  match bs with
  | [] => trivial
  | [_] => trivial
  | b :: c :: cs =>
    refine ⟨?_, ?_, ?_⟩
    · rw [RForest.length_ofList]; simp
    · refine RForest.noEquality_ofList _ fun t ht => ?_
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at ht
      rcases ht with ⟨p, _, rfl⟩ | rfl <;> trivial
    · refine RForest.normal_ofList _ fun t ht => ?_
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at ht
      rcases ht with ⟨p, _, rfl⟩ | rfl
      · exact ⟨trivial, trivial⟩
      · trivial

theorem siteTree_nodes_le (o k : ℕ) (bs : List ℕ) : (siteTree o k bs).nodes ≤ 2 * bs.length + 1 := by
  match bs with
  | [] => simp [siteTree, RTree.nodes]
  | [_] => simp [siteTree, RTree.nodes]
  | b :: c :: cs =>
    simp only [siteTree, RTree.nodes, RForest.nodes_ofList, List.map_append, List.map_map, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have : ∀ l : List (ℕ × ℕ), (l.map ((RTree.nodes) ∘ fun p => RTree.crossing (o + p.2) (o + p.2) true
        (.corner (p.1 + 2)))).sum = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Function.comp,
          RTree.nodes]; ring
    rw [this]
    simp [List.length_zipIdx]
    omega

/-- The number of program nodes of a vertex of half-degree `m`: `3` for `m = 1`, `4m` for `m ≥ 2`. -/
def nodesPerSite (m : ℕ) : ℕ := 2 * m + 1 + 2 * (m - 1) + min 1 (m - 1)

/-- **The program node of a site** at the position `j`, for a site of the shore `s`, weight-readout wire `w`,
half-degree `m` and first node `o` (`siteProgram`). -/
def siteNode (C : EntranceCodes) (s : Bool) (w m o j : ℕ) : SymPlGH.NativeOwner.WordNode ℕ ℕ :=
  if j = 0 then .letter w true
  else if j ≤ m then .letter (C.classWire s m j) false
  else if j ≤ 2 * m then .dual (o + (j - m))
  else if j < 3 * m then .letter (C.classWire s 1 1) false
  else if j < 2 * m + 1 + 2 * (m - 1) then .dual (o + (j + 1 - m))
  else .dual (o + 1)

/-- **The program nodes of a vertex** of the shore `s`, weight-readout wire `w` and half-degree `m`, written from `o`:
the leaf of the string of the readout (the dual of its wire type, as the readout reads it); the leaves of the class
wires that cross the legs of the corners `2, …, m` and the leaf of the class wire `W_{s,m}` that joins the box of the
weight to the split box of the last corner (the nodes `o + j`, `1 ≤ j ≤ m`); their duals (the nodes `o + m + j`); the
leaves of the class wires `W_{s,1}` kept by the split boxes `split_{k+1}` in their sectors (the nodes `o + 2m + k`,
`1 ≤ k < m`); their duals (the nodes `o + 3m - 1 + k`); and, for `m ≥ 2`, a second dual of the leaf `o + 1`
(the node `o + 4m - 1`), the incidence leg of the first sector. -/
def siteProgram (C : EntranceCodes) (s : Bool) (w m o : ℕ) : WordProgram :=
  (List.range (nodesPerSite m)).map (siteNode C s w m o)

theorem length_siteProgram (C : EntranceCodes) (s : Bool) (w m o : ℕ) :
    (siteProgram C s w m o).length = nodesPerSite m := by
  simp [siteProgram]

theorem getElem?_siteProgram (C : EntranceCodes) (s : Bool) (w m o j : ℕ) (hj : j < nodesPerSite m) :
    (siteProgram C s w m o)[j]? = some (siteNode C s w m o j) := by
  simp [siteProgram, List.getElem?_range hj]

/-- **The leaf of the wire `W_{s,1}` of the sector** `k` of a site of half-degree `m` with nodes from `o`: at the first
corner the leaf `o + 1` of the class wire that crosses the leg of the second corner (for `m = 1` the wire of the
box `w_f`), at a later corner the leaf `o + 2m + k` of the wire kept by the split box. -/
def keepNode (m o k : ℕ) : ℕ := if k = 0 then o + 1 else o + 2 * m + k

/-- **The dual of the leaf of the wire `W_{s,1}` of the sector** `k`: the incidence leg of the sector; in the first
sector of a vertex of half-degree `m ≥ 2` the last node of the site, a dual of `o + 1` of its own, apart from the dual
`o + m + 1` that the split box of the next sector reads. -/
def keepDual (m o k : ℕ) : ℕ :=
  if k = 0 then (if 2 ≤ m then o + (2 * m + 1 + 2 * (m - 1)) else o + m + 1) else o + 3 * m - 1 + k

/-- **The items of the `i`-th unshaded sector** of a vertex of half-degree `m` with program nodes from `o`: the far
side of the crossing on the leg of the corner `i` (for `i ≥ 1`), the readout (in the last sector), and the near side
of the crossing on the leg of the corner `i + 1` (for `i + 1 < m`). -/
def sectorItems (o m i : ℕ) : List RItem :=
  (if 1 ≤ i then [⟨o + i, some true, o + i⟩] else []) ++ (if i + 1 = m then [⟨o, none, o⟩] else []) ++
    (if i + 1 < m then [⟨o + (i + 1), some false, o + (i + 1)⟩] else [])

/-! ## The record of an instance -/

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)

/-- The half-degree of a site. -/
def halfDegree (v : PublicExteriorSite (seedGraph x)) : ℕ := (siteBlacks x v).length

/-- The rotation read on dart numbers (the number itself off the map). -/
def rotNum (d : ℕ) : ℕ := if h : d < (board D x).dartCount then ((board D x).rotation ⟨d, h⟩).val else d

/-- The inverse rotation read on dart numbers (the number itself off the map). -/
def rotBack (d : ℕ) : ℕ :=
  if h : d < (board D x).dartCount then (((board D x).rotationPermutation (board_wellFormed x)).symm ⟨d, h⟩).val
  else d

/-- **The shaded darts of a site in the order of the inverse rotation**: from a shaded dart of the site, every second
dart of the inverse rotation. -/
def siteDarts (v : PublicExteriorSite (seedGraph x)) : List ℕ :=
  (List.range (halfDegree x v)).map fun k => (rotBack x)^[2 * k] ((siteBlacks x v).headD 0)

theorem length_siteDarts (v : PublicExteriorSite (seedGraph x)) : (siteDarts x v).length = halfDegree x v := by
  simp [siteDarts]

/-- **The root dart of a site**: the dart that the rotation takes to the first of its shaded darts, so that its corner
(from it to the next dart of the rotation) is shaded. -/
def siteRoot (v : PublicExteriorSite (seedGraph x)) : ℕ := rotNum x ((siteBlacks x v).headD 0)

/-- The first program node of a site: the half-degrees of the sites before it. -/
def siteOffset (v : PublicExteriorSite (seedGraph x)) : ℕ :=
  (((seedSites x).take ((seedSites x).idxOf v)).map fun u => nodesPerSite (halfDegree x u)).sum

/-- The face permutation of the plane map. -/
def facePerm : Equiv.Perm (Fin (board D x).dartCount) := (board D x).facePermutation (board_wellFormed x)

/-- The site of a dart. -/
def dartSite (d : Fin (board D x).dartCount) : PublicExteriorSite (seedGraph x) := publicBlockFaceHost (seedGraph x) d

/-- The position, among the shaded darts of its site, of the shaded dart before an unshaded dart. -/
def sectorIndex (d : Fin (board D x).dartCount) : ℕ :=
  (siteDarts x (dartSite x d)).idxOf (((board D x).rotationPermutation (board_wellFormed x)).symm d).val

/-- **The items of the sector of an unshaded dart.** -/
def dartItems (d : Fin (board D x).dartCount) : List RItem :=
  sectorItems (siteOffset x (dartSite x d)) (halfDegree x (dartSite x d)) (sectorIndex x d)

/-- A dart is at the left shore. -/
def AtLeft (d : Fin (board D x).dartCount) : Prop := (publicBlockFaceHost (seedGraph x) d).isLeft = true

/-- **The first dart of an unshaded face**: an unshaded dart of the left shore, the least such dart of its face. -/
def IsFaceStart (d : Fin (board D x).dartCount) : Prop :=
  computedCheckerboardBit (board D x) d = false ∧ AtLeft x d ∧
    ∀ e, (facePerm x).SameCycle d e → AtLeft x e → d ≤ e

open Classical in
/-- The first darts of the unshaded faces, in increasing order. -/
def faceStarts : List (Fin (board D x).dartCount) :=
  (List.finRange (board D x).dartCount).filter fun d => decide (IsFaceStart x d)

/-- **The face walk** from a dart. -/
def faceWalk (d : Fin (board D x).dartCount) : List (Fin (board D x).dartCount) :=
  (List.range (Function.minimalPeriod (facePerm x) d)).map fun k => ((facePerm x) ^ k) d

/-- The darts of a walk taken two at a time. -/
def pairsOf {α : Type} : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: l => [a, b] :: pairsOf l

theorem length_pairsOf {α : Type} : ∀ l : List α, 2 * (pairsOf l).length ≤ l.length + 1
  | [] => by simp [pairsOf]
  | [a] => by simp [pairsOf]
  | a :: b :: l => by
    have := length_pairsOf l
    simp only [pairsOf, List.length_cons]
    omega

/-! ## The expressions -/

/-- **An expression as a tree**: a node without references (a fixed tensor, a cup), the rotation of the output of an
expression, the juxtaposition of two, the closing of the output at a letter position by the pairing, and a fixed
scalar times an expression. -/
inductive ETree
  | node (e : ENode)
  | rot (t : ETree) (k : ℕ)
  | juxt (a b : ETree)
  | close (t : ETree) (i p : ℕ)
  | scalar (c : ℕ) (t : ETree)

/-- **The nodes of an expression tree**, written from the address `base` (each node after the nodes it refers to),
with the address of its root. -/
def ETree.emit : ETree → ℕ → List ENode × ℕ
  | .node e, base => ([e], base)
  | .rot t k, base => ((t.emit base).1 ++ [.rotate (t.emit base).2 k], base + (t.emit base).1.length)
  | .juxt a b, base =>
    ((a.emit base).1 ++ (b.emit (base + (a.emit base).1.length)).1 ++
        [.juxt (a.emit base).2 (b.emit (base + (a.emit base).1.length)).2],
      base + (a.emit base).1.length + (b.emit (base + (a.emit base).1.length)).1.length)
  | .close t i p, base => ((t.emit base).1 ++ [.close (t.emit base).2 i p], base + (t.emit base).1.length)
  | .scalar c t, base => ((t.emit base).1 ++ [.scalar c (t.emit base).2], base + (t.emit base).1.length)

/-- The number of nodes of an expression tree. -/
def ETree.size : ETree → ℕ
  | .node _ => 1
  | .rot t _ => t.size + 1
  | .juxt a b => a.size + b.size + 1
  | .close t _ _ => t.size + 1
  | .scalar _ t => t.size + 1

theorem ETree.length_emit : ∀ (t : ETree) (base : ℕ), (t.emit base).1.length = t.size
  | .node _, _ => rfl
  | .rot t _, base => by simp [ETree.emit, ETree.size, ETree.length_emit t base]
  | .juxt a b, base => by
    simp [ETree.emit, ETree.size, ETree.length_emit a base, ETree.length_emit b]
    omega
  | .close t _ _, base => by simp [ETree.emit, ETree.size, ETree.length_emit t base]
  | .scalar _ t, base => by simp [ETree.emit, ETree.size, ETree.length_emit t base]

/-- **The sector of a corner, on numbers** (`sectorTree`); the incidence leg is `keepDual m o k`. -/
def sectorTreeN (C : EntranceCodes) (s : Bool) (key m o k : ℕ) : ETree :=
  if m = 1 then .node (.fixed (C.wbox key) [] [o + 2, o])
  else if k = 0 then .node (.cup (keepDual m o k))
  else if k + 1 < m then .rot (.node (.fixed (C.split s (k + 1)) [] [o + k + 1, keepDual m o k, o + m + k])) 1
  else .close (.juxt (.rot (.node (.fixed (C.split s m) [] [o + m, keepDual m o k, o + 2 * m - 1])) 1)
    (.node (.fixed (C.wbox key) [] [o + 2 * m, o]))) 2 (o + m)

/-- **The content of a pair of sectors, on numbers**, with the leaves `nR`, `nL` of the wires `W_{s,1}` of the two
sectors, the sectors `tR`, `tL` and the number `lenR` of legs of the sector of the right shore (`pairTree`). -/
def pairTreeN (C : EntranceCodes) (nR nL : ℕ) (tR tL : ETree) (lenR : ℕ) : ETree :=
  .close (.juxt (.rot (.close (.juxt (.rot (.node (.fixed C.edgeBox [] [nR, nL])) 1) tR) 1 nR) 1) tL) lenR nL

/-- **The sector of the `k`-th unshaded corner of a vertex** (the corner `c_{k+1}`) of the shore `s`, weight code
`key`, half-degree `m` and first program node `o`, with its incidence leg (the class wire `W_{s,1}` to the box of the
edge) first, then its legs in contour order: for `m = 1` the box `w_f`; at the first corner the cup of `W_{s,1}`; at a
middle corner the split box of the corner, its first leg rotated to the end; at the last corner the split box closed
against the box `w_f` on the class wire `W_{s,m}`. The boxes stand at their own words: `w_f` on `W_{s,m}^∨ Z^∨`,
the split box of the corner `i` on `W_{s,i} W_{s,1}^∨ W_{s,i-1}^∨`; the incidence leg is the dual of
the leaf of the sector's own wire `W_{s,1}` (`keepDual m o k`), the dual of the node `o + j` is the node `o + m + j`. -/
def sectorTree (s : Bool) (key m o k : ℕ) : ETree := sectorTreeN C s key m o k

theorem sectorTree_size_le (s : Bool) (key m o k : ℕ) : (sectorTree C s key m o k).size ≤ 5 := by
  unfold sectorTree sectorTreeN
  split_ifs <;> simp [ETree.size]

/-- The sector of an unshaded dart. -/
def dartTree (d : Fin (board D x).dartCount) : ETree :=
  sectorTree C (shoreSide (dartSite x d)) (wt (dartSite x d)) (halfDegree x (dartSite x d))
    (siteOffset x (dartSite x d)) (sectorIndex x d)

/-- The leaf of the wire `W_{s,1}` of the sector of an unshaded dart. -/
def dartKeep (d : Fin (board D x).dartCount) : ℕ :=
  keepNode (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d)

/-- The dual of the leaf of the wire `W_{s,1}` of the sector of an unshaded dart: its incidence leg. -/
def dartKeepDual (d : Fin (board D x).dartCount) : ℕ :=
  keepDual (halfDegree x (dartSite x d)) (siteOffset x (dartSite x d)) (sectorIndex x d)

/-- **The content of two consecutive sectors at the ends of an edge**, the sector of the right shore first: the box
`ed` of the edge on the leaves of the wires `W_{R,1}`, `W_{L,1}` of the two sectors, rotated, against the incidence
leg of the sector of the right shore; the result rotated and the sector of the left shore with its incidence leg
closed against the leg `W_{L,1}` of the box. -/
def pairTree (dR dL : Fin (board D x).dartCount) : ETree :=
  pairTreeN C (dartKeep x dR) (dartKeep x dL) (dartTree C x wt dR) (dartTree C x wt dL) (dartItems x dR).length

theorem pairTree_size_le (dR dL : Fin (board D x).dartCount) : (pairTree C x wt dR dL).size ≤ 17 := by
  have h1 := sectorTree_size_le C (shoreSide (dartSite x dR)) (wt (dartSite x dR)) (halfDegree x (dartSite x dR))
    (siteOffset x (dartSite x dR)) (sectorIndex x dR)
  have h2 := sectorTree_size_le C (shoreSide (dartSite x dL)) (wt (dartSite x dL)) (halfDegree x (dartSite x dL))
    (siteOffset x (dartSite x dL)) (sectorIndex x dL)
  simp only [pairTree, pairTreeN, dartTree, ETree.size] at h1 h2 ⊢
  omega

/-- The content of the darts of a face taken two at a time against the walk. -/
def pairTrees : List (Fin (board D x).dartCount) → List ETree
  | dR :: dL :: l => pairTree C x wt dR dL :: pairTrees l
  | _ => []

/-- The juxtaposition of a list of expressions, each juxtaposed with the content so far. -/
def juxtAll : List ETree → ETree
  | [] => .node (.fixed C.edgeBox [] [])
  | t :: ts => ts.foldl ETree.juxt t

theorem size_foldl_juxt : ∀ (ts : List ETree) (t : ETree),
    (ts.foldl ETree.juxt t).size = t.size + (ts.map fun u => u.size + 1).sum
  | [], t => by simp
  | u :: ts, t => by
    rw [List.foldl_cons, size_foldl_juxt ts (t.juxt u)]
    simp [ETree.size]
    ring

/-- **The content of a face**: the juxtaposition of its pairs of sectors, against the walk. -/
def faceTree (d : Fin (board D x).dartCount) : ETree := juxtAll C (pairTrees C x wt (faceWalk x d).reverse)

theorem length_pairTrees_le : ∀ l : List (Fin (board D x).dartCount), 2 * (pairTrees C x wt l).length ≤ l.length
  | dR :: dL :: l => by
    have := length_pairTrees_le l
    simp only [pairTrees, List.length_cons]
    omega
  | [] => by simp [pairTrees]
  | [_] => by simp [pairTrees]

theorem sum_pairTrees_le : ∀ l : List (Fin (board D x).dartCount),
    ((pairTrees C x wt l).map fun u => u.size + 1).sum ≤ 9 * l.length
  | dR :: dL :: l => by
    have := sum_pairTrees_le l
    have := pairTree_size_le C x wt dR dL
    simp only [pairTrees, List.map_cons, List.sum_cons, List.length_cons]
    omega
  | [] => by simp [pairTrees]
  | [_] => by simp [pairTrees]

theorem faceTree_size_le (d : Fin (board D x).dartCount) : (faceTree C x wt d).size ≤ 9 * (faceWalk x d).length + 1 := by
  have h := sum_pairTrees_le C x wt (faceWalk x d).reverse
  rw [List.length_reverse] at h
  unfold faceTree juxtAll
  cases hp : pairTrees C x wt (faceWalk x d).reverse with
  | nil => simp [ETree.size]
  | cons t ts =>
    rw [size_foldl_juxt]
    rw [hp] at h
    simp only [List.map_cons, List.sum_cons] at h
    omega

/-- The expression with the fixed scalars `cs` multiplying it. -/
def withScalars (t : ETree) (cs : List ℕ) : ETree := cs.foldl (fun u c => ETree.scalar c u) t

theorem size_withScalars : ∀ (cs : List ℕ) (t : ETree), (withScalars t cs).size = t.size + cs.length
  | [], t => rfl
  | c :: cs, t => by
    unfold withScalars
    rw [List.foldl_cons]
    have := size_withScalars cs (ETree.scalar c t)
    unfold withScalars at this
    rw [this]
    simp [ETree.size]
    ring

/-- The faces and the expressions, written face after face from the address `base`, the first face with the content
`first` and the others with the content of their pairs. -/
def facesFrom : ℕ → List (Fin (board D x).dartCount) → List ETree →
    List (List ℕ × List (List RItem) × ℕ) × List ENode
  | _, [], _ => ([], [])
  | base, d :: ds, ts =>
    let t := ts.headD (faceTree C x wt d)
    let w := faceWalk x d
    let rest := facesFrom (base + (t.emit base).1.length) ds []
    ((w.map Fin.val, w.map (dartItems x), (t.emit base).2) :: rest.1, (t.emit base).1 ++ rest.2)

/-- **The fixed scalars taken out at the entrance**: one for the weight of every vertex and one for each of the
`|E|/2` boxes of the edges. -/
def entranceScalars : List ℕ :=
  (seedSites x).map (fun v => C.vscalar (wt v)) ++ List.replicate (edges D x / 2) C.escalar

/-- **The content of the outer face** (the first face): the content of its pairs times the fixed scalars of the
entrance. -/
def outerTree : List ETree :=
  ((faceStarts x).take 1).map fun d => withScalars (faceTree C x wt d) (entranceScalars C x wt)

/-- **The record of the diagram `D₀` of an instance** at the weight codes `wt` of its sites (Lemma 14.21): the content
of the outer face carries the fixed scalars taken out at the entrance. -/
def entranceAt : Record where
  graph := dartCode x
  vertexTrees := (seedSites x).map fun v =>
    (siteRoot x v, siteTree (siteOffset x v) (C.readout (wt v)) (siteDarts x v))
  stretches := []
  faces := (facesFrom C x wt 0 (faceStarts x) (outerTree C x wt)).1
  program := (seedSites x).flatMap fun v =>
      siteProgram C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) (siteOffset x v)
  exprs := (facesFrom C x wt 0 (faceStarts x) (outerTree C x wt)).2
  forms := (facesFrom C x wt 0 (faceStarts x) (outerTree C x wt)).1.map fun f => ⟨f.2.2, none, none, f.2.2⟩
  q := edges D x / 2

/-! ## The counts at the entrance -/

theorem treesNormal_of_stretches (r : Record) (h1 : ∀ v ∈ r.vertexTrees, v.2.Normal) (h2 : r.stretches = []) :
    r.TreesNormal :=
  ⟨fun v hv => Or.inl (h1 v hv), by rw [h2]; simp⟩

theorem length_seedSites : (seedSites x).length = vertices D x := by
  simp [seedSites, vertices, seedGraph]

theorem sum_halfDegree : ((seedSites x).map (halfDegree x)).sum = edges D x := by
  have hl : ∀ i, 2 * halfDegree x (Sum.inl i) = (seedGraph x).val.leftDegree i := fun i =>
    two_mul_siteBlacks x (Sum.inl i)
  have hr : ∀ i, 2 * halfDegree x (Sum.inr i) = (seedGraph x).val.rightDegree i := fun i =>
    two_mul_siteBlacks x (Sum.inr i)
  have valid := Classical.choose (seedGraph x).property
  have sl := (seedGraph x).val.sum_leftDegree valid
  have sr := (seedGraph x).val.sum_rightDegree valid
  simp only [seedSites, List.map_append, List.map_map, List.sum_append]
  rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
  simp only [Function.comp]
  have e1 : 2 * ∑ i, halfDegree x (Sum.inl i) = edges D x := by
    rw [Finset.mul_sum]; simp only [hl]; exact sl
  have e2 : 2 * ∑ i, halfDegree x (Sum.inr i) = edges D x := by
    rw [Finset.mul_sum]; simp only [hr]; exact sr
  omega

theorem edges_pos : 0 < edges D x := by
  have h := x.val.property.1.2.1
  rw [dartCount_publicBlockFaceMap] at h
  simpa [edges] using h

/-- The record has `|E|/2` as its exponent: the shaded darts of the left shore. -/
theorem entrance_q : (entranceAt C x wt).q = (dartCode x).leftShaded := by
  rw [leftShaded_dartCode]; rfl

theorem entrance_graph : (entranceAt C x wt).graph = dartCode x := rfl

theorem entrance_vertexTrees : (entranceAt C x wt).vertexTrees = (seedSites x).map fun v =>
    (siteRoot x v, siteTree (siteOffset x v) (C.readout (wt v)) (siteDarts x v)) := rfl

theorem entrance_stretches : (entranceAt C x wt).stretches = [] := rfl

theorem entrance_exprs : (entranceAt C x wt).exprs = (facesFrom C x wt 0 (faceStarts x) (outerTree C x wt)).2 := rfl

theorem length_entranceScalars : (entranceScalars C x wt).length = vertices D x + edges D x / 2 := by
  simp [entranceScalars, length_seedSites]

theorem facePerm_pow_black (k : ℕ) (d : Fin (board D x).dartCount) :
    computedCheckerboardBit (board D x) (((facePerm x) ^ k) d) = computedCheckerboardBit (board D x) d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, facePerm, MapCode.facePermutation_apply, black_face x]
    exact ih

/-- The unshaded darts number `|E|`. -/
theorem card_unshaded : (Finset.univ.filter fun d : Fin (board D x).dartCount =>
    computedCheckerboardBit (board D x) d = false).card = edges D x := by
  have e : (Finset.univ.filter fun d : Fin (board D x).dartCount => computedCheckerboardBit (board D x) d = false) =
      shoreColour x true false ∪ shoreColour x false false := by
    ext d
    simp only [shoreColour, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases (publicBlockFaceHost (seedGraph x) d).isRight <;> simp
  rw [e, Finset.card_union_of_disjoint]
  · have h1 := card_shore x true
    have h2 := card_shore x false
    have h3 := two_mul_card_shoreColour x true
    have h4 := two_mul_card_shoreColour x false
    omega
  · rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [shoreColour, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1] at h2
    exact absurd h2.1 (by decide)

/-- A list of distinct unshaded darts has at most `|E|` entries. -/
theorem length_le_of_unshaded (l : List (Fin (board D x).dartCount)) (hl : l.Nodup)
    (h : ∀ d ∈ l, computedCheckerboardBit (board D x) d = false) : l.length ≤ edges D x := by
  classical
  rw [← card_unshaded x, ← List.toFinset_card_of_nodup hl]
  refine Finset.card_le_card fun d hd => ?_
  simp only [List.mem_toFinset] at hd
  simp [h d hd]

theorem unshaded_of_mem_walks {d : Fin (board D x).dartCount} (hd : d ∈ (faceStarts x).flatMap (faceWalk x)) :
    computedCheckerboardBit (board D x) d = false := by
  classical
  obtain ⟨s, hs, hd⟩ := List.mem_flatMap.mp hd
  simp only [faceWalk, List.mem_map] at hd
  obtain ⟨k, -, rfl⟩ := hd
  simp only [faceStarts, List.mem_filter, decide_eq_true_eq] at hs
  rw [facePerm_pow_black]
  exact hs.2.1

/-- **One tree for each vertex.** -/
theorem length_entrance_vertexTrees : (entranceAt C x wt).vertexTrees.length = vertices D x := by
  rw [entrance_vertexTrees, List.length_map, length_seedSites]

/-- Every site has half-degree at least one. -/
theorem one_le_halfDegree (v : PublicExteriorSite (seedGraph x)) : 1 ≤ halfDegree x v := by
  have := seed_live x v
  unfold halfDegree
  cases hl : siteBlacks x v with
  | nil => exact absurd hl this
  | cons a l => simp

theorem length_le_sum_halfDegree (l : List (PublicExteriorSite (seedGraph x))) :
    l.length ≤ (l.map (halfDegree x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => have := one_le_halfDegree x a; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- The vertices of half-degree at least two. -/
def sitesTwo : List (PublicExteriorSite (seedGraph x)) := (seedSites x).filter fun v => 2 ≤ halfDegree x v

/-- **The program has `4|E| - |V| + |V₂|` nodes**, `|V₂|` the number of vertices of half-degree at least two. -/
theorem entrance_programNodes :
    (entranceAt C x wt).programNodes = 4 * edges D x - vertices D x + (sitesTwo x).length := by
  simp only [Record.programNodes, entranceAt, List.length_flatMap, length_siteProgram]
  have h := sum_halfDegree x
  have hl := length_seedSites x
  have e : ∀ l : List (PublicExteriorSite (seedGraph x)),
      (l.map fun v => nodesPerSite (halfDegree x v)).sum + l.length =
        4 * (l.map (halfDegree x)).sum + (l.filter fun v => 2 ≤ halfDegree x v).length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      have := one_le_halfDegree x a
      rw [List.filter_cons]
      simp only [List.map_cons, List.sum_cons, List.length_cons, nodesPerSite] at ih ⊢
      split_ifs with h2
      · simp only [decide_eq_true_eq] at h2
        simp only [List.length_cons]
        have : min 1 (halfDegree x a - 1) = 1 := by omega
        omega
      · simp only [decide_eq_true_eq] at h2
        have : min 1 (halfDegree x a - 1) = 0 := by omega
        omega
  have h4 := e (seedSites x)
  have hv := length_le_sum_halfDegree x (seedSites x)
  rw [h, hl] at h4
  rw [h, hl] at hv
  unfold sitesTwo
  rw [Nat.eq_sub_of_add_eq h4]
  omega

/-- **The program has at most `4|E|` nodes.** -/
theorem entrance_programNodes_le : (entranceAt C x wt).programNodes ≤ 4 * edges D x := by
  rw [entrance_programNodes]
  have h1 : (sitesTwo x).length ≤ vertices D x := by
    rw [← length_seedSites x]; exact List.length_filter_le _ _
  have h2 := length_le_sum_halfDegree x (seedSites x)
  rw [length_seedSites, sum_halfDegree] at h2
  omega

theorem treesNormal_map {α : Type} (l : List α) (f : α → ℕ) (g : α → RTree) (h : ∀ a, (g a).Normal) :
    ∀ v ∈ l.map (fun a => (f a, g a)), v.2.Normal := by
  intro v hv
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  exact h a

attribute [local irreducible] siteBlacks siteOffset seedSites in
/-- **The trees of the entrance are in normal form.** -/
theorem entrance_treesNormal : (entranceAt C x wt).TreesNormal := by
  refine treesNormal_of_stretches _ ?_ (entrance_stretches C x wt)
  rw [entrance_vertexTrees]
  exact treesNormal_map (seedSites x) (fun v => siteRoot x v)
    (fun v => siteTree (siteOffset x v) (C.readout (wt v)) (siteDarts x v))
    fun u => siteTree_normal (siteOffset x u) (C.readout (wt u)) (siteDarts x u)

theorem sum_siteTree_nodes_le (l : List (PublicExteriorSite (seedGraph x))) :
    (l.map fun v => (siteTree (siteOffset x v) (C.readout (wt v)) (siteDarts x v)).nodes).sum ≤
      2 * (l.map (halfDegree x)).sum + l.length := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have := siteTree_nodes_le (siteOffset x v) (C.readout (wt v)) (siteDarts x v)
    rw [length_siteDarts] at this
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **The trees have at most `2|E| + |V|` nodes.** -/
theorem entrance_treeNodes_le : (entranceAt C x wt).treeNodes ≤ 2 * edges D x + vertices D x := by
  have h := sum_siteTree_nodes_le C x wt (seedSites x)
  rw [sum_halfDegree, length_seedSites] at h
  unfold Record.treeNodes
  rw [entrance_stretches, entrance_vertexTrees, List.map_nil, List.sum_nil, add_zero, List.map_map]
  simpa only [Function.comp_def] using h

theorem nodup_flatten_faceWalks : ((faceStarts x).flatMap (faceWalk x)).Nodup := by
  classical
  rw [List.nodup_flatMap]
  refine ⟨fun d _ => ?_, ?_⟩
  · unfold faceWalk
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    have hab' : (⇑(facePerm x))^[a] d = (⇑(facePerm x))^[b] d := by simpa [Equiv.Perm.coe_pow] using hab
    exact Function.iterate_injOn_Iio_minimalPeriod ha hb hab'
  · have hs : (faceStarts x).Nodup := (List.nodup_finRange _).filter _
    refine hs.pairwise_of_forall_ne fun d hd e he hne => ?_
    rw [Function.onFun, List.disjoint_iff_ne]
    rintro a ha b hb rfl
    simp only [faceWalk, List.mem_map] at ha hb
    obtain ⟨i, _, hi⟩ := ha
    obtain ⟨j, _, hj⟩ := hb
    simp only [faceStarts, List.mem_filter, decide_eq_true_eq] at hd he
    have hde : (facePerm x).SameCycle d e :=
      ⟨-(j : ℤ) + i, by rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hi, zpow_neg, zpow_natCast, ← hj]; simp⟩
    exact hne (le_antisymm (hd.2.2.2 e hde he.2.2.1) (he.2.2.2 d hde.symm hd.2.2.1))

theorem length_facesFrom_le : ∀ (base : ℕ) (ds : List (Fin (board D x).dartCount)) (ts : List ETree) (e : ℕ),
    (∀ t ∈ ts.head?, ∀ d ∈ ds.head?, t.size ≤ (faceTree C x wt d).size + e) →
    (facesFrom C x wt base ds ts).2.length ≤ 9 * (ds.flatMap (faceWalk x)).length + ds.length + e
  | _, [], _, _, _ => by simp [facesFrom]
  | base, d :: ds, ts, e, h => by
    simp only [facesFrom, List.length_append, List.flatMap_cons, List.length_cons, ETree.length_emit]
    try simp only [List.length_append] at *
    have h3 := length_facesFrom_le (base + ((ts.headD (faceTree C x wt d)).emit base).1.length) ds [] 0 (by simp)
    simp only [ETree.length_emit] at h3
    have h1 := faceTree_size_le C x wt d
    have h2 : (ts.headD (faceTree C x wt d)).size ≤ (faceTree C x wt d).size + e := by
      cases ts with
      | nil => simp
      | cons t ts => exact h t (by simp) d (by simp)
    omega

/-- **The expressions have at most `11|G|` nodes.** -/
theorem entrance_exprNodes_le : (entranceAt C x wt).exprNodes ≤ 11 * gsize D x := by
  have h := length_facesFrom_le C x wt 0 (faceStarts x) (outerTree C x wt) (entranceScalars C x wt).length (by
    intro t ht d hd
    unfold outerTree at ht
    cases hf : faceStarts x with
    | nil => rw [hf] at hd; simp at hd
    | cons d' l =>
      rw [hf] at ht hd
      simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.head?_cons,
        Option.mem_def, Option.some.injEq] at ht hd
      subst ht hd
      rw [size_withScalars])
  classical
  have hw : ((faceStarts x).flatMap (faceWalk x)).length ≤ edges D x :=
    length_le_of_unshaded x _ (nodup_flatten_faceWalks x) fun d hd => unshaded_of_mem_walks x hd
  have hs : (faceStarts x).length ≤ edges D x := by
    refine length_le_of_unshaded x _ ((List.nodup_finRange _).filter _) fun d hd => ?_
    simp only [faceStarts, List.mem_filter, decide_eq_true_eq] at hd
    exact hd.2.1
  have hsc := length_entranceScalars C x wt
  unfold Record.exprNodes gsize
  rw [entrance_exprs]
  omega

/-- **The bounds of Lemma 14.23 hold at the entrance**: trees in normal form with fewer than `8|G|` nodes, a program
of at most `42|G|²` nodes and expressions of at most `160|G|²` nodes. -/
theorem entrance_bounded : (entranceAt C x wt).TreesNormal ∧ Bounded (gsize D x) (entranceAt C x wt) := by
  refine ⟨entrance_treesNormal C x wt, ?_, ?_, ?_⟩
  · have := entrance_treeNodes_le C x wt
    have := edges_pos x
    unfold gsize
    omega
  · have := entrance_programNodes_le C x wt
    have h1 : gsize D x ≤ gsize D x ^ 2 := Nat.le_self_pow (by norm_num) _
    unfold gsize at h1 ⊢
    omega
  · have := entrance_exprNodes_le C x wt
    have h1 : gsize D x ≤ gsize D x ^ 2 := Nat.le_self_pow (by norm_num) _
    omega

/-- **The entrance of Lemma 14.23** (Lemma 14.21 without the value): the record of `D₀` has the remaining graph `G`,
the exponent `q = |E|/2`, the number of shaded darts of the left shore; one tree for each vertex; program
nodes (one leaf for each auxiliary wire, with the duals and a second dual at each vertex of half-degree at least two,
`4|E| - |V| + |V₂|`, at most `4|E|`); trees in normal form with at
most `2|E| + |V|` nodes; at most `11|G|` expression nodes; and the bounds of Lemma 14.23. -/
theorem entranceAt_counts :
    (entranceAt C x wt).graph = dartCode x ∧ (entranceAt C x wt).q = edges D x / 2 ∧
      (entranceAt C x wt).q = (dartCode x).leftShaded ∧ (entranceAt C x wt).vertexTrees.length = vertices D x ∧
      (entranceAt C x wt).programNodes = 4 * edges D x - vertices D x + (sitesTwo x).length ∧
      (entranceAt C x wt).programNodes ≤ 4 * edges D x ∧ (entranceAt C x wt).treeNodes ≤ 2 * edges D x + vertices D x ∧
      (entranceAt C x wt).exprNodes ≤ 11 * gsize D x ∧
      (entranceAt C x wt).TreesNormal ∧ Bounded (gsize D x) (entranceAt C x wt) :=
  ⟨rfl, rfl, entrance_q C x wt, length_entrance_vertexTrees C x wt, entrance_programNodes C x wt,
    entrance_programNodes_le C x wt, entrance_treeNodes_le C x wt, entrance_exprNodes_le C x wt, entrance_bounded C x wt⟩

/-- The marks of a site. -/
def siteMarkList (v : PublicExteriorSite (seedGraph x)) : List ℕ :=
  Sum.elim (fun i => x.val.val.val.val.leftMarks i) (fun i => x.val.val.val.val.rightMarks i) v

/-- **The weight code of a site**: the code `w s marks m` of its shore, its marks and its half-degree. -/
def siteWeight (w : Bool → List ℕ → ℕ → ℕ) (v : PublicExteriorSite (seedGraph x)) : ℕ :=
  w (shoreSide v) (siteMarkList x v) (halfDegree x v)

/-- **The record of the diagram `D₀` of an instance** (Lemma 14.21), with the weight code `w s marks m` of a site of
the shore `s` with the marks `marks` and the half-degree `m`. -/
def entrance (w : Bool → List ℕ → ℕ → ℕ) : Record := entranceAt C x (siteWeight x w)

/-- **The entrance of Lemma 14.23** (Lemma 14.21 without the value): the record of `D₀` has the remaining graph `G`,
the exponent `q = |E|/2`, the number of shaded darts of the left shore; one tree for each vertex; program
nodes (one leaf for each auxiliary wire, with the duals and a second dual at each vertex of half-degree at least two,
`4|E| - |V| + |V₂|`, at most `4|E|`); trees in normal form with at
most `2|E| + |V|` nodes; at most `11|G|` expression nodes; and the bounds of Lemma 14.23. -/
theorem entrance_counts (w : Bool → List ℕ → ℕ → ℕ) :
    (entrance C x w).graph = dartCode x ∧ (entrance C x w).q = edges D x / 2 ∧
      (entrance C x w).q = (dartCode x).leftShaded ∧ (entrance C x w).vertexTrees.length = vertices D x ∧
      (entrance C x w).programNodes = 4 * edges D x - vertices D x + (sitesTwo x).length ∧
      (entrance C x w).programNodes ≤ 4 * edges D x ∧ (entrance C x w).treeNodes ≤ 2 * edges D x + vertices D x ∧
      (entrance C x w).exprNodes ≤ 11 * gsize D x ∧
      (entrance C x w).TreesNormal ∧ Bounded (gsize D x) (entrance C x w) :=
  entranceAt_counts C x (siteWeight x w)

end Instance

end SymPlGH.Paper.Section14Record
