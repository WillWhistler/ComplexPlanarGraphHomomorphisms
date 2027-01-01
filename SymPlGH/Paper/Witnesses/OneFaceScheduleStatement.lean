module

public import SymPlGH.Paper.Witnesses.OneFaceEmbedStatement
public import SymPlGH.Paper.ListFacts
public import SymPlGH.Bridge.Numeric.NumericMapFaceParentDartProgram
public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceRepresentativeProgram

/-!
# Growing a tree of the dual: the reading schedule of one plane component

The schedule of Section 48 on one connected plane component. Number
the dart `(e, b)` as `2e + [b]`. The rotation rows and the reversal of darts
give the tables of a combinatorial map, and its faces are named by their least
dart. Take the face of dart `0` as the root and rank every face by its distance
from the root in the dual graph. Order the other faces by rank, ties by
name. Each such face has a parent dart, a dart whose face has a smaller rank
and whose reverse lies on the face. Deleting the edges of the parent darts in
this order adds one new face to the current face at each step: the current
face is the union of the faces processed so far. The reading order reads the
endpoints of the deleted edges as they come, each vertex once, and then the
remaining vertices in index order.

After `k` vertices are read, the deleted edges are the longest initial part of
the schedule whose endpoints are all read. This file defines the schedule,
the stage after `k` read vertices (its graph code, its rotation rows and a
dart of the current face, all renumbered after the deletion), and states
what is proved about them: the deleted graph stays connected and of genus
zero, every read vertex has a corner on the current face, and the pinned value
of the stage is the sum over the colourings of the product over the edges not
deleted.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open SymPlGH.Bridge

/-! ### The map tables and the faces -/

/-- The number `2e + [b]` of the dart `(e, b)`. -/
def rawDartNumber (a : ℕ × Bool) : ℕ := 2 * a.1 + if a.2 then 1 else 0

/-- Each entry of a cyclic row with the entry after it. -/
def rowSuccessors (row : List ℕ) : List (ℕ × ℕ) := row.zip (row.rotate 1)

theorem mem_rowSuccessors {l : List ℕ} (hl : l.Nodup) {a : ℕ} (ha : a ∈ l) :
    (a, l.formPerm a) ∈ rowSuccessors l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  rw [List.formPerm_apply_getElem _ hl]
  unfold rowSuccessors
  have hlen : (l.zip (l.rotate 1)).length = l.length := by simp
  refine List.mem_iff_getElem.mpr ⟨i, by omega, ?_⟩
  rw [List.getElem_zip, List.getElem_rotate]

theorem map_fst_rowSuccessors (l : List ℕ) : (rowSuccessors l).map Prod.fst = l :=
  List.map_fst_zip (by simp)

/-- The dart numbers `0, 1, …, 2m - 1`, two for each edge. -/
def dartNumbers (x : RawComponent) : List ℕ :=
  (List.range x.2.1.length).flatMap fun e => [2 * e, 2 * e + 1]

/-- Every numbered dart of the rows with the next dart of its row. -/
def successorPairs (x : RawComponent) : List (ℕ × ℕ) :=
  x.2.2.flatMap fun row => rowSuccessors (row.map rawDartNumber)

/-- The rotation table: the next dart around its vertex, for every dart. -/
def rotationTable (x : RawComponent) : List ℕ :=
  (dartNumbers x).map fun d =>
    ((successorPairs x).map Prod.snd)[((successorPairs x).map Prod.fst).idxOf d]?.getD 0

/-- The reversal table: `2e ↔ 2e + 1`. -/
def pairingTable (x : RawComponent) : List ℕ :=
  (List.range x.2.1.length).flatMap fun e => [2 * e + 1, 2 * e]

/-- The two tables of the combinatorial map. -/
def mapTables (x : RawComponent) : List ℕ × List ℕ := (rotationTable x, pairingTable x)

/-- The face of every dart, named by its least dart. -/
noncomputable def faceIds (x : RawComponent) : List ℕ :=
  numericMapAllFaceIdentifiersProgram.run (mapTables x)

/-- The rank of a face: its distance in the dual graph from the face of dart `0`. -/
noncomputable def faceRank (x : RawComponent) (f : ℕ) : ℕ :=
  numericMapFaceFirstArrivalProgram.run ((mapTables x, 0), f)

/-- The faces other than the root, ordered by rank, ties by name. -/
noncomputable def scheduleFaces (x : RawComponent) : List ℕ :=
  (List.range (2 * x.2.1.length + 2)).flatMap fun r =>
    (numericMapFaceRepresentatives (mapTables x)).filter fun f => decide (f ≠ 0 ∧ faceRank x f = r)

/-- The parent dart of each scheduled face: the first dart whose face has a
smaller rank and whose reverse lies on the face. -/
noncomputable def scheduleDarts (x : RawComponent) : List ℕ :=
  (scheduleFaces x).filterMap fun f =>
    (numericMapFaceParentDartProgram.run ((mapTables x, 0), f)).map Prod.fst

/-- The edges deleted by the schedule, in order. -/
noncomputable def scheduleEdges (x : RawComponent) : List ℕ := (scheduleDarts x).map (· / 2)

/-! ### The reading order -/

/-- The two endpoints of an edge. -/
def edgeEnds (x : RawComponent) (e : ℕ) : List ℕ :=
  [(x.2.1.getD e (0, 0)).1, (x.2.1.getD e (0, 0)).2]

/-- The entries of a list at their first occurrence, in order. -/
def firstOccurrences (l : List ℕ) : List ℕ :=
  (l.mapIdx fun i v => if i = l.idxOf v then [v] else []).flatten

/-- The vertices read once the first `i` scheduled edges are deleted. -/
noncomputable def readUpTo (x : RawComponent) (i : ℕ) : List ℕ :=
  firstOccurrences (((scheduleEdges x).take i).flatMap (edgeEnds x))

/-- The vertices read along the whole schedule. -/
noncomputable def treeRead (x : RawComponent) : List ℕ := readUpTo x (scheduleEdges x).length

/-- **The reading order**: the endpoints of the scheduled edges as they come,
then the remaining vertices in index order. -/
noncomputable def readingOrder (x : RawComponent) : List ℕ :=
  treeRead x ++ (List.range x.1).filter fun v => decide (v ∉ treeRead x)

/-! ### The stage after `k` read vertices -/

/-- The number of edges deleted once `k` vertices are read: the scheduled
edges whose endpoints, with those of all earlier ones, are among them. -/
noncomputable def stageCount (x : RawComponent) (k : ℕ) : ℕ :=
  ((List.range (scheduleEdges x).length).filter fun i => decide
      ((readUpTo x (i + 1)).length ≤ k)).length

/-- The edges deleted once `k` vertices are read. -/
noncomputable def stageEdges (x : RawComponent) (k : ℕ) : List ℕ := (scheduleEdges x).take
    (stageCount x k)

/-- The original faces merged into the current face once `k` vertices are read. -/
noncomputable def stageFaces (x : RawComponent) (k : ℕ) : List ℕ := 0 :: (scheduleFaces x).take
    (stageCount x k)

/-- The number of a dart of the current face: the first dart not deleted
whose original face is merged. -/
noncomputable def stageFaceNumber (x : RawComponent) (k : ℕ) : ℕ :=
  ((dartNumbers x).filter fun d =>
    decide (d / 2 ∉ stageEdges x k ∧ (faceIds x).getD d 0 ∈ stageFaces x k)).headD 0

/-- The edges kept after deleting `S`, by their old indices, in order. -/
def keptEdges (x : RawComponent) (S : List ℕ) : List ℕ :=
  (List.range x.2.1.length).filter fun e => decide (e ∉ S)

/-- A dart after deleting `S`: its edge renumbered among the kept edges. -/
def renumberDart (x : RawComponent) (S : List ℕ) (a : ℕ × Bool) : ℕ × Bool :=
  ((keptEdges x S).idxOf a.1, a.2)

/-- The graph code of the stage: all vertices, the kept edges. -/
noncomputable def stageCode (x : RawComponent) (k : ℕ) : GraphCode :=
  ⟨x.1, (keptEdges x (stageEdges x k)).map fun e => x.2.1.getD e (0, 0)⟩

/-- The rotation rows of the stage: each row without the deleted darts, renumbered. -/
noncomputable def stageRows (x : RawComponent) (k : ℕ) : List (List (ℕ × Bool)) :=
  x.2.2.map fun row =>
    (row.filter fun a => decide (a.1 ∉ stageEdges x k)).map (renumberDart x (stageEdges x k))

/-- The dart of the current face, renumbered. -/
noncomputable def stageFaceDart (x : RawComponent) (k : ℕ) : ℕ × Bool :=
  renumberDart x (stageEdges x k) (stageFaceNumber x k / 2, decide (stageFaceNumber x k % 2 = 1))

/-- Everything about the stage that a program prints: the deleted edges, the
graph code (vertex count, edges), the rows and the face dart. -/
noncomputable def stageData (x : RawComponent) (k : ℕ) :
    List ℕ × (((ℕ × List (ℕ × ℕ)) × List (List (ℕ × Bool))) × (ℕ × Bool)) :=
  (stageEdges x k, (((stageCode x k).vertices, (stageCode x k).edges), stageRows x k),
      stageFaceDart x k)

/-- The bits of the stage data, the vertex count in unary. -/
abbrev stageDataBits :
    BitEncoding (List ℕ × (((ℕ × List (ℕ × ℕ)) × List (List (ℕ × Bool))) × (ℕ × Bool))) :=
  prodBitEncoding (listBitEncoding natBitEncoding)
    (prodBitEncoding
      (prodBitEncoding
        (prodBitEncoding unaryNatBitEncoding
          (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)))
        (listBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding boolBitEncoding))))
      (prodBitEncoding natBitEncoding boolBitEncoding))

/-! ### Programs -/

/-- **Polynomial-time schedule**: programs for the reading order and for the
stage data after `k` read vertices. -/
structure SchedulePrograms where
  order : Program RawComponent (List ℕ) rawComponentBits.toFinEncoding
      (listBitEncoding natBitEncoding)
  order_run : ∀ x, order.run x = readingOrder x
  stage : Program (RawComponent × ℕ)
    (List ℕ × (((ℕ × List (ℕ × ℕ)) × List (List (ℕ × Bool))) × (ℕ × Bool)))
    (prodBitEncoding rawComponentBits.toFinEncoding natBitEncoding) stageDataBits
  stage_run : ∀ x k, stage.run (x, k) = stageData x k

/-! ### The stage as a pinned plane input -/

/-- A dart of a code with `m` edges, from its edge index and side. -/
def typedDart (m : ℕ) (a : ℕ × Bool) : Option (Dart (Fin m)) :=
  if h : a.1 < m then some (⟨a.1, h⟩, a.2) else none

/-- The row of the vertex `v` in the stage, with typed darts. -/
noncomputable def stageRow (x : RawComponent) (k v : ℕ) : List
    (Dart (Fin (stageCode x k).edges.length)) :=
  ((stageRows x k).getD v []).filterMap (typedDart _)

/-- **The stage rows form a rotation system**: the stage code is valid, each
row lists every dart at its vertex once, and the typed rows print as the stage
rows. -/
def StageRowsSpec : Prop :=
  ∀ (c : PlaneComponent) (k : ℕ), (stageCode c.raw k).Valid ∧
    (∀ v, (stageRow c.raw k v).Nodup) ∧
    (∀ (h : (stageCode c.raw k).Valid) (v : Fin (stageCode c.raw k).vertices) a,
      a ∈ stageRow c.raw k v.val ↔ ((codeGraph (stageCode c.raw k) h).dartPair a).1 = v) ∧
    List.ofFn (fun v : Fin (stageCode c.raw k).vertices =>
      (stageRow c.raw k v.val).map fun a => (a.1.val, a.2)) = stageRows c.raw k

/-- The rotation system of the stage. -/
noncomputable def stageRotation (h : StageRowsSpec) (c : PlaneComponent) (k : ℕ) :
    RotationRows (codeGraph (stageCode c.raw k) (h c k).1) where
  row v := stageRow c.raw k v.val
  nodup v := (h c k).2.1 v.val
  mem v a := (h c k).2.2.1 (h c k).1 v a

/-- **The invariants of the dual-tree schedule** (Section 48). After
`k` vertices are read, the stage graph is connected; when it has an edge, it
has genus zero, the face dart is a dart of it, and every vertex among the first
`k` read has a corner on the face of that dart; when it has no edge, there is
at most one vertex. -/
def StageFaceSpec (h : StageRowsSpec) : Prop :=
  ∀ (c : PlaneComponent) (k : ℕ),
    (∀ u v, (codeGraph (stageCode c.raw k) (h c k).1).componentSetoid Finset.univ u v) ∧
    (0 < (stageCode c.raw k).edges.length →
      (stageCode c.raw k).vertices + Fintype.card (stageRotation h c k).Face =
        (stageCode c.raw k).edges.length + 2) ∧
    (0 < (stageCode c.raw k).edges.length →
      ∃ hf : (stageFaceDart c.raw k).1 < (stageCode c.raw k).edges.length,
        ∀ v : Fin (stageCode c.raw k).vertices, v.val ∈ (readingOrder c.raw).take k →
          ∃ a, ((codeGraph (stageCode c.raw k) (h c k).1).dartPair a).1 = v ∧
            (stageRotation h c k).faceOf a =
              (stageRotation h c k).faceOf (⟨(stageFaceDart c.raw k).1, hf⟩,
                  (stageFaceDart c.raw k).2)) ∧
    ((stageCode c.raw k).edges.length = 0 → (stageCode c.raw k).vertices ≤ 1)

/-- **The pinned plane input of a stage**: the stage graph with its rotation
system, the face of the face dart, and pins at vertices among the first `k`
read. -/
noncomputable def stageInput {q : ℕ} (h : StageRowsSpec) (hF : StageFaceSpec h) (c : PlaneComponent)
    (k : ℕ) (pins : List (Fin c.graph.vertices × Fin q))
    (hpins : ∀ p ∈ pins, p.1.val ∈ (readingOrder c.raw).take k)
    (hm : 0 < (stageCode c.raw k).edges.length) : PinnedFaceInput q where
  graph := stageCode c.raw k
  valid := (h c k).1
  rotation := stageRotation h c k
  connected := (hF c k).1
  genusZero := (hF c k).2.1
  face := (⟨(stageFaceDart c.raw k).1, ((hF c k).2.2.1 hm).fst⟩, (stageFaceDart c.raw k).2)
  pins := pins
  cofacial p hp _ := ((hF c k).2.2.1 hm).snd p.1 (hpins p hp)

/-- **What the schedule reads** (Section 48): the reading order is a
permutation of the vertices; the deleted edges are distinct edges, each with
both endpoints among the first `k` read. -/
def ScheduleReadSpec : Prop :=
  ∀ c : PlaneComponent,
    (readingOrder c.raw).Perm (List.range c.graph.vertices) ∧
    ∀ k, (stageEdges c.raw k).Nodup ∧
      ∀ e ∈ stageEdges c.raw k, e < c.graph.edges.length ∧
        ∀ v ∈ edgeEnds c.raw e, v ∈ (readingOrder c.raw).take k

open SymPlGH.GHStatement in
open scoped Classical in
/-- **The value of a stage** is the sum over the colourings agreeing with the
pins of the product over the edges not deleted. -/
def StageValueSpec (h : StageRowsSpec) (hF : StageFaceSpec h) : Prop :=
  ∀ {q : ℕ} (P : Presentation q) (c : PlaneComponent) (k : ℕ)
      (pins : List (Fin c.graph.vertices × Fin q))
    (hpins : ∀ p ∈ pins, p.1.val ∈ (readingOrder c.raw).take k)
    (hm : 0 < (stageCode c.raw k).edges.length),
    pinnedValue P (stageInput h hF c k pins hpins hm) =
      ∑ σ : Fin c.graph.vertices → Fin q,
        if ∀ p ∈ pins, σ p.1 = p.2 then
          ∏ e ∈ Finset.univ.filter (fun e : Fin c.graph.edges.length => e.val ∉ stageEdges c.raw k),
            P.interaction.table (σ ((codeGraph c.graph c.valid).src e))
              (σ ((codeGraph c.graph c.valid).dst e))
        else 0

end SymPlGH.Paper.Witnesses
