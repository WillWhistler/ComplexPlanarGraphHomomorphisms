module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Relation
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The finite graphs of the loop groups (Theorem 44.3 and Section 44)

Section 44 with Theorem 44.3. A *loop graph* has a rectangle of positions
`[h_L] × [h_R]`, finitely many vertices, each under one position (`part`), for every position `c` and vertex
`x` the image `edge c x` of `x` under the corner `z_c W z_{part x}` (Step 2 of Theorem 44.3), and a list of formal
loops, the relators. A *letter* `(x, c, true)` is the `W`-edge from `x` to `edge c x`, and `(x, c, false)` its
reverse, the edge of the dual corner. Words are read in the order of traversal.

The checks of the loop graph (`LoopGraph.Checks`, Section 44):
* the parts are nonempty, every corner map sends the vertices under `d` bijectively onto those under `c`;
* each diagonal bisection fixes every vertex there and its edges are relators;
* in both independence identities, for both signs, the two paths at every source have the same
  target and their difference (the literal string `A B⁻¹`) is a relator;
* for each sign and each horizontal ratio at a source there is a ratio of the other sign at that source with
  the same ends and a listed difference, and likewise vertically;
* the relators are closed under inversion.

Elementary steps (Section 44) insert or delete a relator or an adjacent inverse pair in a word
(`LoopGraph.Step`); `LoopGraph.StepIn s t N u v` says that `N` steps lead from `u` to `v` through paths from
`s` to `t`, so that every insertion and deletion is in a matching context.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

/-- **A loop graph** (for Theorem 44.3): positions, vertices under positions, corner maps and relators. -/
structure LoopGraph where
  /-- The rows of the rectangle of positions. -/
  hL : ℕ
  /-- The columns of the rectangle of positions. -/
  hR : ℕ
  /-- The number of vertices. -/
  nv : ℕ
  /-- The position of a vertex. -/
  part : Fin nv → Fin hL × Fin hR
  /-- The image of a vertex under the corner of `W` into a position Theorem 44.3. -/
  edge : Fin hL × Fin hR → Fin nv → Fin nv
  /-- The listed relators: formal loops of letters `(source, position, sign)`. -/
  rels : List (List (Fin nv × (Fin hL × Fin hR) × Bool))

namespace LoopGraph

variable (g : LoopGraph)

/-- The positions of the graph. -/
abbrev Pos := Fin g.hL × Fin g.hR

/-- A letter: `(x, c, true)` is the `W`-edge from `x` to `edge c x`, `(x, c, false)` its reverse. -/
abbrev Letter := Fin g.nv × g.Pos × Bool

/-- The source of a letter. -/
def src (a : g.Letter) : Fin g.nv := if a.2.2 then a.1 else g.edge a.2.1 a.1

/-- The target of a letter. -/
def tgt (a : g.Letter) : Fin g.nv := if a.2.2 then g.edge a.2.1 a.1 else a.1

/-- The inverse letter. -/
def inv1 (a : g.Letter) : g.Letter := (a.1, a.2.1, !a.2.2)

/-- The inverse word: reversed, letters inverted. -/
def inv (w : List g.Letter) : List g.Letter := (w.map g.inv1).reverse

/-- **A path** from `x` to `y`: consecutive letters match. -/
def Path : Fin g.nv → Fin g.nv → List g.Letter → Prop
  | x, y, [] => x = y
  | x, y, a :: w => g.src a = x ∧ Path (g.tgt a) y w

/-- The vertex reached from `x` along a word, if the word is a path from `x`. -/
def follow : Fin g.nv → List g.Letter → Option (Fin g.nv)
  | x, [] => some x
  | x, a :: w => if g.src a = x then follow (g.tgt a) w else none

/-! ### Corner maps -/

/-- The preimage of `y` under the corner map into `c` among the vertices under `d`, if any. -/
def pre (c d : g.Pos) (y : Fin g.nv) : Option (Fin g.nv) :=
  (List.finRange g.nv).find? fun x => decide (g.part x = d ∧ g.edge c x = y)

/-- **The corner maps are bijections between parts** (Theorem 44.3), parts nonempty. -/
def Structural : Prop :=
  (∀ c : g.Pos, ∃ x, g.part x = c) ∧ (∀ c x, g.part (g.edge c x) = c) ∧
    ∀ c d : g.Pos, ∀ y, g.part y = c → ∃! x, g.part x = d ∧ g.edge c x = y

/-! ### The checks of the loop graph (Section 44) -/

/-- The horizontal ratio of sign `σ` at the source `x` under `(l, s)`, through `(i, j)` to `(l, r)`
(the first independence identity): for `W`, `w_(lr,ij) w_(ls,ij)⁻¹`; for `W^∨`, `w_(ij,lr)⁻¹ w_(ij,ls)`. -/
def hRatio (σ : Bool) (r : Fin g.hR) (i : Fin g.hL) (j : Fin g.hR) (x : Fin g.nv) :
    Option (List g.Letter) :=
  if σ then
    (g.pre (g.part x) (i, j) x).map fun y => [(y, g.part x, false), (y, ((g.part x).1, r), true)]
  else
    let y := g.edge (i, j) x
    (g.pre (i, j) ((g.part x).1, r) y).map fun z => [(x, (i, j), true), (z, (i, j), false)]

/-- The vertical ratio of sign `σ` at the source `x` under `(k, r)`, through `(i, j)` to `(l, r)`
(the second independence identity). -/
def vRatio (σ : Bool) (l : Fin g.hL) (i : Fin g.hL) (j : Fin g.hR) (x : Fin g.nv) :
    Option (List g.Letter) :=
  if σ then
    (g.pre (g.part x) (i, j) x).map fun y => [(y, g.part x, false), (y, (l, (g.part x).2), true)]
  else
    let y := g.edge (i, j) x
    (g.pre (i, j) (l, (g.part x).2) y).map fun z => [(x, (i, j), true), (z, (i, j), false)]

/-- Two optional paths from `x` have the same end and their difference is a relator: the literal string
`A B⁻¹`, read in product order, is traversed as `B⁻¹` followed by `A`. -/
def Agree (A B : Option (List g.Letter)) (x : Fin g.nv) : Prop :=
  ∃ a b, A = some a ∧ B = some b ∧ g.follow x a = g.follow x b ∧ (g.follow x a).isSome ∧ g.inv b ++ a ∈ g.rels

/-- **The checks of the loop graph** (Section 44). -/
def Checks : Prop :=
  g.Structural ∧
  -- diagonal bisections fix their vertices and are relators
  (∀ x, g.edge (g.part x) x = x ∧ [(x, g.part x, true)] ∈ g.rels) ∧
  -- the independence identities, both signs
  (∀ σ r i j j' x, g.Agree (g.hRatio σ r i j x) (g.hRatio σ r i j' x) x) ∧
  (∀ σ l i i' j x, g.Agree (g.vRatio σ l i j x) (g.vRatio σ l i' j x) x) ∧
  -- the ratios of one sign occur for the other sign
  (∀ σ r i j x, ∃ i' j', g.Agree (g.hRatio σ r i j x) (g.hRatio (!σ) r i' j' x) x) ∧
  (∀ σ l i j x, ∃ i' j', g.Agree (g.vRatio σ l i j x) (g.vRatio (!σ) l i' j' x) x) ∧
  -- relators are loops, closed under inversion
  (∀ w ∈ g.rels, ∃ x, g.Path x x w) ∧ (∀ w ∈ g.rels, g.inv w ∈ g.rels)

/-! ### Elementary steps (Section 44) -/

/-- **An elementary step**: insert or delete a relator or an adjacent inverse pair. -/
inductive Step : List g.Letter → List g.Letter → Prop
  | insRel (u v r : List g.Letter) : r ∈ g.rels → Step (u ++ v) (u ++ r ++ v)
  | delRel (u v r : List g.Letter) : r ∈ g.rels → Step (u ++ r ++ v) (u ++ v)
  | insPair (u v : List g.Letter) (a : g.Letter) : Step (u ++ v) (u ++ [a, g.inv1 a] ++ v)
  | delPair (u v : List g.Letter) (a : g.Letter) : Step (u ++ [a, g.inv1 a] ++ v) (u ++ v)

/-- **`N` elementary steps between paths from `s` to `t`** lead from `u` to `v`: every intermediate word
is a path from `s` to `t`, so every relator and every inverse pair is inserted or deleted in a matching
context (Section 44). -/
def StepIn (s t : Fin g.nv) : ℕ → List g.Letter → List g.Letter → Prop
  | 0, u, v => u = v ∧ g.Path s t u
  | N + 1, u, v => g.Path s t u ∧ ∃ w, g.Step u w ∧ StepIn s t N w v

end LoopGraph

end SymPlGH.Decision.Loops
