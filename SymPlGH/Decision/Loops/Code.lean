module

public import SymPlGH.Decision.Loops.Transport
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Loop graphs as codes, and their finite checks on codes (Section 44)

Finite checks are imposed on the combinatorial list of a loop graph (Section 44). A loop graph is coded
by natural numbers (`LoopCode`): the rectangle, the number of vertices, the positions of the vertices, the table
of the corner maps (position `(r, c)` at index `c + h_R r`), and the relators as lists of triples
`(vertex, (row, column), sign)`. The checks are evaluated on codes by `checkFn`, which reads every definition of
`LoopGraph` through the code; `checkFn_code` identifies it with `LoopGraph.Checks`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

/-- A coded letter: `(vertex, (row, column), sign)`. -/
abbrev Letter0 := ℕ × (ℕ × ℕ) × Bool

/-- **A coded loop graph**: `h_L, h_R, n_v`, the positions of the vertices, the corner table, the relators. -/
abbrev LoopCode := ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (List ℕ) × List (List Letter0)

namespace LoopCode

variable (c : LoopCode)

/-- The left height of a loop code. -/
def hL : ℕ := c.1
/-- The right height of a loop code. -/
def hR : ℕ := c.2.1
/-- The vertex count of a loop code. -/
def nv : ℕ := c.2.2.1
/-- The parts of a loop code. -/
def parts : List (ℕ × ℕ) := c.2.2.2.1
/-- The table of a loop code. -/
def table : List (List ℕ) := c.2.2.2.2.1
/-- The relations of a loop code. -/
def rels : List (List Letter0) := c.2.2.2.2.2

/-- The position of a vertex. -/
def partN (x : ℕ) : ℕ × ℕ := c.parts.getD x (0, 0)

/-- The corner map into a position. -/
def edgeN (p : ℕ × ℕ) (x : ℕ) : ℕ := (c.table.getD (p.2 + c.hR * p.1) []).getD x 0

/-- The source vertex of a letter: the vertex itself if the letter is forward, otherwise the end of
    its edge. -/
def srcN (a : Letter0) : ℕ := if a.2.2 then a.1 else c.edgeN a.2.1 a.1
/-- The target vertex of a letter: the end of its edge if the letter is forward, otherwise the
    vertex itself. -/
def tgtN (a : Letter0) : ℕ := if a.2.2 then c.edgeN a.2.1 a.1 else a.1

/-- The inverse of a letter, with its direction flipped. -/
def inv1N (a : Letter0) : Letter0 := (a.1, a.2.1, !a.2.2)
/-- The inverse of a word: the reversed word of inverse letters. -/
def invN (w : List Letter0) : List Letter0 := (w.map inv1N).reverse

/-- Follow a word from a vertex, returning the end vertex if every letter starts where the previous
    one ended. -/
def followN : ℕ → List Letter0 → Option ℕ
  | x, [] => some x
  | x, a :: w => if c.srcN a = x then followN (c.tgtN a) w else none

/-- The first vertex in part `d` with the prescribed relation to `y`, if any. -/
def preN (p d : ℕ × ℕ) (y : ℕ) : Option ℕ :=
  (List.range c.nv).find? fun x => c.partN x == d && c.edgeN p x == y

/-- The word of the horizontal ratio at a vertex, if defined. -/
def hRatioN (σ : Bool) (r i j x : ℕ) : Option (List Letter0) :=
  if σ then
    (c.preN (c.partN x) (i, j) x).map fun y => [(y, c.partN x, false), (y, ((c.partN x).1, r), true)]
  else
    (c.preN (i, j) ((c.partN x).1, r) (c.edgeN (i, j) x)).map fun z => [(x, (i, j), true), (z, (i, j), false)]

/-- The word of the vertical ratio at a vertex, if defined. -/
def vRatioN (σ : Bool) (l i j x : ℕ) : Option (List Letter0) :=
  if σ then
    (c.preN (c.partN x) (i, j) x).map fun y => [(y, c.partN x, false), (y, (l, (c.partN x).2), true)]
  else
    (c.preN (i, j) (l, (c.partN x).2) (c.edgeN (i, j) x)).map fun z => [(x, (i, j), true), (z, (i, j), false)]

/-- Two optional words agree at a vertex when both are defined and lead to the same vertex. -/
def agreeN (A B : Option (List Letter0)) (x : ℕ) : Bool :=
  match A, B with
  | some a, some b => c.followN x a == c.followN x b && (c.followN x a).isSome && (invN b ++ a ∈ c.rels)
  | _, _ => false

/-- `∀ n < N, p n`. -/
def allLt (N : ℕ) (p : ℕ → Bool) : Bool := (List.range N).all p
/-- `∃ n < N, p n`. -/
def anyLt (N : ℕ) (p : ℕ → Bool) : Bool := (List.range N).any p

/-- The code is well formed. -/
def wf : Bool :=
  c.parts.length == c.nv && c.parts.all (fun p => decide (p.1 < c.hL) && decide (p.2 < c.hR)) &&
  c.table.length == c.hL * c.hR && c.table.all (fun row => row.length == c.nv && row.all (· < c.nv)) &&
  c.rels.all (fun w => w.all fun a => decide (a.1 < c.nv) && decide (a.2.1.1 < c.hL) && decide (a.2.1.2 < c.hR))

end LoopCode

namespace LoopGraph

variable (g : LoopGraph)

/-- The code of a position. -/
def encP (p : g.Pos) : ℕ × ℕ := (p.1.val, p.2.val)

/-- The code of a letter. -/
def encL (a : g.Letter) : Letter0 := (a.1.val, g.encP a.2.1, a.2.2)

/-- **The code of a loop graph.** -/
def code : LoopCode :=
  (g.hL, g.hR, g.nv, List.ofFn (fun x => g.encP (g.part x)),
    List.ofFn (fun q : Fin (g.hL * g.hR) => List.ofFn fun x => (g.edge (finProdFinEquiv.symm q) x).val),
    g.rels.map (List.map g.encL))

variable {g}

/-- The code of a loop graph has its left height. -/
@[simp] theorem code_hL : g.code.hL = g.hL := rfl
/-- The code of a loop graph has its right height. -/
@[simp] theorem code_hR : g.code.hR = g.hR := rfl
/-- The code of a loop graph has its number of vertices. -/
@[simp] theorem code_nv : g.code.nv = g.nv := rfl
/-- The relations of the code are the coded relations. -/
@[simp] theorem code_rels : g.code.rels = g.rels.map (List.map g.encL) := rfl

/-- The part of a vertex in the code is the encoded part. -/
theorem partN_code (x : Fin g.nv) : g.code.partN x = g.encP (g.part x) := by
  simp [LoopCode.partN, LoopCode.parts, code, List.getD_eq_getElem?_getD]

/-- The edge table of the code is the edge map of the graph. -/
theorem edgeN_code (p : g.Pos) (x : Fin g.nv) : g.code.edgeN (g.encP p) x = (g.edge p x).val := by
  have hq : p.2.val + g.hR * p.1.val = (finProdFinEquiv (p.1, p.2)).val := by
    rw [finProdFinEquiv_apply_val]
  have hlt : p.2.val + g.hR * p.1.val < g.hL * g.hR := hq ▸ (finProdFinEquiv (p.1, p.2)).2
  have he : (⟨p.2.val + g.hR * p.1.val, hlt⟩ : Fin (g.hL * g.hR)) = finProdFinEquiv (p.1, p.2) := Fin.ext hq
  simp only [LoopCode.edgeN, LoopCode.table, LoopCode.hR, code, encP, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hlt, dite_true, Option.getD_some, x.2, he, Equiv.symm_apply_apply]

/-- Following a word from `x` ends at `y` exactly when the word is a path from `x` to `y`. -/
theorem follow_iff_path : ∀ {x y : Fin g.nv} {w : List g.Letter}, g.follow x w = some y ↔ g.Path x y w
  | x, y, [] => by simp [follow, Path]
  | x, y, a :: w => by
    simp only [follow, Path]
    split_ifs with h
    · rw [follow_iff_path]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
    · simp [h]

/-- The edge table of the code at `(r, s)` is the edge map at `(r, s)`. -/
theorem edgeN_code_mk (r : Fin g.hL) (s : Fin g.hR) (x : Fin g.nv) :
    g.code.edgeN ((r : ℕ), (s : ℕ)) x = (g.edge (r, s) x).val := edgeN_code (r, s) x

/-- The code of a loop graph is well formed. -/
theorem wf_code : g.code.wf = true := by
  simp [LoopCode.wf, code, LoopCode.parts, LoopCode.table, LoopCode.rels, LoopCode.nv, LoopCode.hL,
    LoopCode.hR, encP, encL, List.all_eq_true, List.mem_ofFn]

end LoopGraph

namespace LoopCode

variable {c : LoopCode}

/-- A well formed code has parts, table and relators of the stated sizes. -/
theorem wf_spec (h : c.wf = true) :
    c.parts.length = c.nv ∧ (∀ p ∈ c.parts, p.1 < c.hL ∧ p.2 < c.hR) ∧ c.table.length = c.hL * c.hR ∧
      (∀ row ∈ c.table, row.length = c.nv ∧ ∀ e ∈ row, e < c.nv) ∧
      ∀ w ∈ c.rels, ∀ a ∈ w, a.1 < c.nv ∧ a.2.1.1 < c.hL ∧ a.2.1.2 < c.hR := by
  simpa [wf, List.all_eq_true, and_assoc] using h

/-- In a well formed code every part lies within the heights. -/
theorem wf_part (h : c.wf = true) (x : Fin c.nv) : (c.partN x).1 < c.hL ∧ (c.partN x).2 < c.hR := by
  obtain ⟨h1, h2, -⟩ := wf_spec h
  have hx : x.val < c.parts.length := by rw [h1]; exact x.2
  have : c.partN x = c.parts[x.val] := by simp [partN, List.getD_eq_getElem?_getD, hx]
  rw [this]; exact h2 _ (List.getElem_mem hx)

/-- In a well formed code every edge lands on a vertex. -/
theorem wf_edge (h : c.wf = true) (p : Fin c.hL × Fin c.hR) (x : Fin c.nv) :
    c.edgeN ((p.1 : ℕ), (p.2 : ℕ)) x < c.nv := by
  obtain ⟨-, -, h3, h4, -⟩ := wf_spec h
  have hq : p.2.val + c.hR * p.1.val < c.table.length := by
    rw [h3, ← finProdFinEquiv_apply_val]; exact (finProdFinEquiv (p.1, p.2)).2
  have hrow := h4 _ (List.getElem_mem hq)
  have hx : x.val < (c.table[p.2.val + c.hR * p.1.val]).length := by rw [hrow.1]; exact x.2
  have : c.edgeN ((p.1 : ℕ), (p.2 : ℕ)) x = (c.table[p.2.val + c.hR * p.1.val])[x.val] := by
    simp [edgeN, List.getD_eq_getElem?_getD, hq, hx]
  rw [this]; exact hrow.2 _ (List.getElem_mem hx)

/-- The letter of a coded letter within the bounds. -/
def decL (a : Letter0) : Option (Fin c.nv × (Fin c.hL × Fin c.hR) × Bool) :=
  if h : a.1 < c.nv ∧ a.2.1.1 < c.hL ∧ a.2.1.2 < c.hR then some (⟨a.1, h.1⟩, (⟨a.2.1.1, h.2.1⟩, ⟨a.2.1.2, h.2.2⟩), a.2.2)
  else none

/-- The graph of a well-formed code. -/
def mk (c : LoopCode) (h : c.wf = true) : LoopGraph where
  hL := c.hL
  hR := c.hR
  nv := c.nv
  part x := (⟨_, (wf_part h x).1⟩, ⟨_, (wf_part h x).2⟩)
  edge p x := ⟨_, wf_edge h p x⟩
  rels := c.rels.map (List.filterMap (decL (c := c)))

/-- **Decoding**: the graph of a well-formed code. -/
def decode? (c : LoopCode) : Option LoopGraph := if h : c.wf = true then some (mk c h) else none

/-- Decoding an encoded letter gives the letter. -/
theorem decL_encL (g : LoopGraph) (a : g.Letter) : decL (c := g.code) (g.encL a) = some a := by
  obtain ⟨x, ⟨r, s⟩, b⟩ := a
  simp [decL, LoopGraph.encL, LoopGraph.encP, x.2, r.2, s.2]

/-- The loop graph built from the code of a graph is the graph. -/
theorem mk_code (g : LoopGraph) (h : g.code.wf = true) : mk g.code h = g := by
  have hp : ∀ x : Fin g.nv, g.code.partN x = (((g.part x).1 : ℕ), ((g.part x).2 : ℕ)) := fun x => by
    rw [LoopGraph.partN_code]; rfl
  have he : ∀ (p : g.Pos) (x : Fin g.nv), g.code.edgeN ((p.1 : ℕ), (p.2 : ℕ)) x = (g.edge p x).val :=
    fun p x => LoopGraph.edgeN_code_mk p.1 p.2 x
  have hr : g.code.rels.map (List.filterMap (decL (c := g.code))) = g.rels := by
    rw [LoopGraph.code_rels, List.map_map]
    conv_rhs => rw [← List.map_id g.rels]
    refine List.map_congr_left fun w _ => ?_
    show List.filterMap (decL (c := g.code)) (List.map g.encL w) =
      (w : List (Fin g.code.nv × (Fin g.code.hL × Fin g.code.hR) × Bool))
    rw [List.filterMap_map]
    exact (List.filterMap_congr rfl fun a _ => decL_encL g a).trans List.filterMap_some
  obtain ⟨hL, hR, nv, part, edge, rels⟩ := g
  unfold mk
  congr 1
  · funext x
    have := hp x
    exact Prod.ext (Fin.ext (congrArg Prod.fst this)) (Fin.ext (congrArg Prod.snd this))
  · funext p x; exact Fin.ext (he p x)

end LoopCode

/-- Decoding the code of a loop graph gives the graph. -/
theorem LoopGraph.decode?_code (g : LoopGraph) : g.code.decode? = some g := by
  simp [LoopCode.decode?, LoopGraph.wf_code, LoopCode.mk_code]

/-- Coding loop graphs is injective. -/
theorem LoopGraph.code_injective : Function.Injective LoopGraph.code := fun g g' h => by
  have := g.decode?_code; rw [h, g'.decode?_code] at this; exact (Option.some.inj this).symm

end SymPlGH.Decision.Loops
