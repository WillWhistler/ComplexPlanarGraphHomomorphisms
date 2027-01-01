module

public import SymPlGH.Paper.OrderEight.Value
public import SymPlGH.Statement.ConnectedBipartiteSides

/-!
# Connected multigraphs that are not plane, with at most thirteen edges

Section 50.4. Up to isomorphism there are `1, 6, 51, 462, 4325` connected multigraphs that are
not plane with `9, 10, 11, 12, 13` edges (loops and parallel edges allowed), and each has a value
of `C₈` in `Ω`. This file fixes the vocabulary and the statements.

* `MultiGraph.Iso`: bijections of the vertices and of the edge occurrences that preserve the
  unordered ends.
* `FourCutsEvenAt G`, `ThreeCutsDivisibleAt G`: the two parities of Section 50.4 on one
  multigraph. `ValueOfParitiesStatement`: they put the value of `C₈` in `Ω`.
* The four operations on graph codes (`GraphCode.addLoop`, `addParallel`, `addPendant`,
  `subdivide`) and the statements that they keep planarity and connectivity both ways
  (`OperationsPlanarStatement`, `OperationsConnectedStatement`), that loops and pendant edges keep
  the two parities both ways (`LoopPendantParitiesStatement`), and that every connected multigraph
  is a core (simple, every degree at least three) or arises from a connected multigraph with one
  edge fewer by one operation (`ReductionStatement`).
* Certificates: an isomorphism of codes by a vertex map (`isoCheck`, `IsoCheckSoundStatement`);
  one step of an enumeration (`StepCert`); a subdivision of `K₅` or `K₃,₃` inside a code
  (`KuratowskiCert`, `KuratowskiCert.Valid`, `KuratowskiSoundStatement`).
* `refine`: colour refinement on a code, with one vertex marked at a time, a function of the isomorphism class
  (`RefineInvariantStatement`), used to tell representatives apart.
* `ValueStatement` and `CensusStatement`: the two printed claims.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight SymPlGH.Paper.Example

/-! ### Isomorphism and connectivity -/

/-- Two multigraphs are isomorphic: bijections of the vertices and of the edge occurrences under
which every edge occurrence keeps its two ends, in either order. -/
def MultiGraph.Iso {V E W F : Type} (G : MultiGraph V E) (H : MultiGraph W F) : Prop :=
  ∃ (v : V ≃ W) (e : E ≃ F), ∀ x,
    (H.src (e x) = v (G.src x) ∧ H.dst (e x) = v (G.dst x)) ∨
      (H.src (e x) = v (G.dst x) ∧ H.dst (e x) = v (G.src x))

/-- A connected multigraph: at least one vertex, and any two vertices joined by a walk. -/
def MultiGraph.Connected {V E : Type} (G : MultiGraph V E) : Prop :=
  Nonempty V ∧ G.Preconnected

/-! ### The two parities on one multigraph -/

section Parities

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E)

/-- The first parity on `G`: any four harmonic vectors cut an even number of edges in common. -/
def FourCutsEvenAt : Prop :=
  ∀ x y₁ y₂ y₃ : V → ZMod 2, IsHarmonic G x → IsHarmonic G y₁ → IsHarmonic G y₂ →
    IsHarmonic G y₃ → Even (cutCount G ![x, y₁, y₂, y₃])

/-- The second parity on `G`: any three vectors of the radical cut a number of edges in common
divisible by four. -/
def ThreeCutsDivisibleAt : Prop :=
  ∀ y₁ y₂ y₃ : V → ZMod 2, InRadical G y₁ → InRadical G y₂ → InRadical G y₃ →
    4 ∣ cutCount G ![y₁, y₂, y₃]

end Parities

/-- **The value from the two parities, on one multigraph** (the proof of Theorem 50.1 uses
planarity only through the two parities). -/
def ValueOfParitiesStatement : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E),
    FourCutsEvenAt G → ThreeCutsDivisibleAt G → IsGaussValue (partitionFunction G orderEight)

/-! ### Graph codes and the four operations -/

namespace GraphCode

/-- The code is valid, connected and has a plane drawing / no plane drawing. -/
def PlaneCode (g : GraphCode) : Prop := ∃ h : g.Valid, (g.toGraph h).IsPlane

def Connected (g : GraphCode) : Prop := ∃ h : g.Valid, MultiGraph.Connected (g.toGraph h)

/-- A loop at `v`. -/
def addLoop (g : GraphCode) (v : ℕ) : GraphCode := ⟨g.vertices, g.edges ++ [(v, v)]⟩

/-- A second copy of the edge occurrence `i`. -/
def addParallel (g : GraphCode) (i : ℕ) : GraphCode :=
  ⟨g.vertices, g.edges ++ [g.edges.getD i (0, 0)]⟩

/-- A new vertex joined to `v` by one edge. -/
def addPendant (g : GraphCode) (v : ℕ) : GraphCode :=
  ⟨g.vertices + 1, g.edges ++ [(v, g.vertices)]⟩

/-- The edge occurrence `i` subdivided by a new vertex. -/
def subdivide (g : GraphCode) (i : ℕ) : GraphCode :=
  let ab := g.edges.getD i (0, 0)
  ⟨g.vertices + 1, g.edges.set i (ab.1, g.vertices) ++ [(g.vertices, ab.2)]⟩

/-- The four operations. -/
inductive Op
  | loop (v : ℕ)
  | parallel (i : ℕ)
  | pendant (v : ℕ)
  | subdivide (i : ℕ)
  deriving DecidableEq, Repr

def apply (g : GraphCode) : Op → GraphCode
  | .loop v => addLoop g v
  | .parallel i => addParallel g i
  | .pendant v => addPendant g v
  | .subdivide i => subdivide g i

/-- The operation applies to the code: its vertex or edge occurrence exists. -/
def Op.Fits (g : GraphCode) : Op → Prop
  | .loop v => v < g.vertices
  | .parallel i => i < g.edges.length
  | .pendant v => v < g.vertices
  | .subdivide i => i < g.edges.length

/-- A core: no loop, no two parallel edge occurrences, every degree at least three. -/
def IsCore (g : GraphCode) : Prop :=
  (∀ p ∈ g.edges, p.1 ≠ p.2) ∧
    (g.edges.map fun p => (min p.1 p.2, max p.1 p.2)).Nodup ∧
    ∀ v < g.vertices, 3 ≤ (g.edges.filter fun p => p.1 = v).length +
      (g.edges.filter fun p => p.2 = v).length

end GraphCode

open SymPlGH.Paper.Census.GraphCode

/-- **The operations keep planarity, both ways.** -/
def OperationsPlanarStatement : Prop :=
  ∀ (g : GraphCode) (o : Op), g.Valid → o.Fits g → g.edges ≠ [] →
    (PlaneCode (apply g o) ↔ PlaneCode g)

/-- **The operations keep connectivity, both ways** (subdividing a loop included). -/
def OperationsConnectedStatement : Prop :=
  ∀ (g : GraphCode) (o : Op), g.Valid → o.Fits g → (Connected (apply g o) ↔ Connected g)

/-- **Loops and pendant edges keep the two parities, both ways**: a loop is never cut and does
not enter the Laplacian, and a pendant vertex carries the bit of its neighbour. -/
def LoopPendantParitiesStatement : Prop :=
  ∀ (g : GraphCode) (v : ℕ) (hg : g.Valid) (_hv : v < g.vertices),
    (∀ h : (addLoop g v).Valid,
      (FourCutsEvenAt ((addLoop g v).toGraph h) ↔ FourCutsEvenAt (g.toGraph hg)) ∧
      (ThreeCutsDivisibleAt ((addLoop g v).toGraph h) ↔ ThreeCutsDivisibleAt (g.toGraph hg))) ∧
    (∀ h : (addPendant g v).Valid,
      (FourCutsEvenAt ((addPendant g v).toGraph h) ↔ FourCutsEvenAt (g.toGraph hg)) ∧
      (ThreeCutsDivisibleAt ((addPendant g v).toGraph h) ↔ ThreeCutsDivisibleAt (g.toGraph hg)))

/-- **Every connected multigraph reduces**: it is isomorphic to a connected core, or to a code
obtained by one operation from a connected code with one edge occurrence fewer. -/
def ReductionStatement : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E), MultiGraph.Connected G → 0 < Fintype.card E →
    ∃ (g : GraphCode) (hg : g.Valid), g.edges.length = Fintype.card E ∧
      MultiGraph.Iso G (g.toGraph hg) ∧
      (IsCore g ∨ ∃ (g' : GraphCode) (o : Op), g'.Valid ∧ o.Fits g' ∧ Connected g' ∧
        g'.edges.length + 1 = Fintype.card E ∧ g = apply g' o)

/-! ### Certificates -/

/-- The edge list of a code with the ends of each occurrence in increasing order, sorted. -/
def normalEdges (g : GraphCode) : List (ℕ × ℕ) :=
  (g.edges.map fun p => (min p.1 p.2, max p.1 p.2)).insertionSort
    fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

/-- **An isomorphism by a vertex map**: `p` lists the image of each vertex of `g`, it is a
permutation of the vertices of `h`, and renaming the ends of `g` by `p` gives the edge
occurrences of `h`. -/
def isoCheck (g h : GraphCode) (p : List ℕ) : Bool :=
  g.vertices == h.vertices && p.length == g.vertices && (p.all fun i => i < h.vertices) &&
    decide p.Nodup && normalEdges ⟨h.vertices, g.edges.map fun e => (p.getD e.1 0, p.getD e.2 0)⟩ ==
      normalEdges h

/-- The check is sound. -/
def IsoCheckSoundStatement : Prop :=
  ∀ (g h : GraphCode) (p : List ℕ) (hg : g.Valid) (hh : h.Valid), isoCheck g h p = true →
    MultiGraph.Iso (g.toGraph hg) (h.toGraph hh)

/-- **One step of an enumeration**: the operation `op` on the representative `src` of the
previous level is isomorphic, by the vertex map `perm`, to the representative `dst` of this
level. -/
structure StepCert where
  src : ℕ
  op : Op
  dst : ℕ
  perm : List ℕ
  deriving Repr

/-- The step is correct for the two lists of representatives. -/
def StepCert.check (prev cur : List GraphCode) (c : StepCert) : Bool :=
  match prev[c.src]?, cur[c.dst]? with
  | some g, some h => isoCheck (apply g c.op) h c.perm
  | _, _ => false

/-- **A subdivision of `K₅` or `K₃,₃`**: the branch vertices (five, or three and three) and, for
each edge of `K₅` or `K₃,₃` in the fixed order, the list of edge occurrences of a path between
its two branch vertices. -/
structure KuratowskiCert where
  k5 : Bool
  branch : List ℕ
  paths : List (List ℕ)
  deriving Repr

/-- The edges of `K₅` and of `K₃,₃` on the branch positions, in the fixed order. -/
def KuratowskiCert.pairs (c : KuratowskiCert) : List (ℕ × ℕ) :=
  if c.k5 then [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
  else [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

/-- The certificate describes a subdivision inside `g`: distinct branch vertices of the right
number; each path is a walk without repeated vertices between its two branch vertices; and two
paths share no edge occurrence and no vertex other than common branch ends. -/
def KuratowskiCert.Valid (g : GraphCode) (c : KuratowskiCert) : Prop :=
  c.branch.Nodup ∧ c.branch.length = (if c.k5 then 5 else 6) ∧
    (∀ v ∈ c.branch, v < g.vertices) ∧ c.paths.length = c.pairs.length ∧
    (c.paths.flatten).Nodup ∧ (∀ i ∈ c.paths.flatten, i < g.edges.length) ∧
    ∀ k < c.paths.length, ∃ walk : List ℕ, walk.Nodup ∧ walk.length = (c.paths.getD k []).length + 1 ∧
      walk.head? = some (c.branch.getD (c.pairs.getD k (0, 0)).1 0) ∧
      walk.getLast? = some (c.branch.getD (c.pairs.getD k (0, 0)).2 0) ∧
      (∀ j < (c.paths.getD k []).length,
        let ab := g.edges.getD ((c.paths.getD k []).getD j 0) (0, 0)
        (ab = (walk.getD j 0, walk.getD (j + 1) 0) ∨ ab = (walk.getD (j + 1) 0, walk.getD j 0))) ∧
      (∀ v ∈ walk, v ∈ c.branch →
        v = c.branch.getD (c.pairs.getD k (0, 0)).1 0 ∨ v = c.branch.getD (c.pairs.getD k (0, 0)).2 0) ∧
      ∀ k' < c.paths.length, k' ≠ k → ∀ v ∈ walk, v ∉ c.branch →
        ∀ i ∈ c.paths.getD k' [], (g.edges.getD i (0, 0)).1 ≠ v ∧ (g.edges.getD i (0, 0)).2 ≠ v

/-- **A code containing a subdivision of `K₅` or `K₃,₃` has no plane drawing.** -/
def KuratowskiSoundStatement : Prop :=
  ∀ (g : GraphCode) (c : KuratowskiCert), g.Valid → c.Valid g → ¬ PlaneCode g

/-! ### Colour refinement -/

/-- A fixed polynomial hash of a list of numbers. -/
def hashList (l : List ℕ) : ℕ := l.foldl (fun h a => (h * 1000003 + a + 1) % 2305843009213693951) 7

/-- The colour of each vertex after one round: its colour and the sorted colours at the other
ends of its edge occurrences (a loop gives its own colour twice). -/
def refineStep (g : GraphCode) (col : List ℕ) : List ℕ :=
  (List.range g.vertices).map fun v =>
    hashList (col.getD v 0 ::
      ((g.edges.flatMap fun p =>
          (if p.1 = v then [col.getD p.2 0] else []) ++ (if p.2 = v then [col.getD p.1 0] else [])
        ).insertionSort (· ≤ ·)))

/-- The colours after `k` rounds, from the colouring `col`. -/
def refineFrom (g : GraphCode) (col : List ℕ) : ℕ → List ℕ
  | 0 => col
  | k + 1 => refineStep g (refineFrom g col k)

/-- **The plain invariant**: the number of vertices and of edge occurrences, and the sorted
colours after `k` rounds from the constant colouring. -/
def refinePlain (g : GraphCode) (k : ℕ) : List ℕ :=
  g.vertices :: g.edges.length ::
    (refineFrom g (List.replicate g.vertices 0) k).insertionSort (· ≤ ·)

/-- **The invariant**: the number of vertices and of edge occurrences, and, for each vertex `w`,
the hash of the sorted colours after `k` rounds from the colouring that marks `w` alone; these
hashes sorted. -/
def refine (g : GraphCode) (k : ℕ) : List ℕ :=
  g.vertices :: g.edges.length :: ((List.range g.vertices).map fun w =>
    hashList ((refineFrom g ((List.range g.vertices).map fun v => if v = w then 1 else 0) k
      ).insertionSort (· ≤ ·))).insertionSort (· ≤ ·)

/-- **Colour refinement is an invariant of the isomorphism class.** -/
def RefineInvariantStatement : Prop :=
  ∀ (g h : GraphCode) (hg : g.Valid) (hh : h.Valid), MultiGraph.Iso (g.toGraph hg) (h.toGraph hh) →
    ∀ k, refinePlain g k = refinePlain h k ∧ refine g k = refine h k

/-! ### The printed claims -/

/-- **Values on small multigraphs that are not plane** (Section 50.4): every connected
multigraph with nine to thirteen edge occurrences that is not plane has a value of `C₈` in `Ω`. -/
def ValueStatement : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), MultiGraph.Connected G →
    ¬ G.IsPlane → 9 ≤ Fintype.card E → Fintype.card E ≤ 13 →
      IsGaussValue (partitionFunction G orderEight)

/-- The printed counts, for `9, …, 13` edges. -/
def census : ℕ → ℕ
  | 9 => 1 | 10 => 6 | 11 => 51 | 12 => 462 | 13 => 4325 | _ => 0

/-- **The census** (Section 50.4): for `n` from nine to thirteen, a list of `census n` codes,
connected, not plane, with `n` edge occurrences, pairwise not isomorphic, such that every
connected multigraph with `n` edge occurrences that is not plane is isomorphic to one of them. -/
def CensusStatement : Prop :=
  ∀ n, 9 ≤ n → n ≤ 13 → ∃ L : List GraphCode, L.length = census n ∧
    (∀ g ∈ L, g.edges.length = n ∧ Connected g ∧ ¬ PlaneCode g) ∧
    (∀ i < L.length, ∀ j < L.length, i ≠ j → ∀ (hi : (L.getD i ⟨0, []⟩).Valid)
      (hj : (L.getD j ⟨0, []⟩).Valid),
      ¬ MultiGraph.Iso ((L.getD i ⟨0, []⟩).toGraph hi) ((L.getD j ⟨0, []⟩).toGraph hj)) ∧
    ∀ {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E), MultiGraph.Connected G → ¬ G.IsPlane →
      Fintype.card E = n → ∃ g ∈ L, ∃ hg : g.Valid, MultiGraph.Iso G (g.toGraph hg)

end SymPlGH.Paper.Census
