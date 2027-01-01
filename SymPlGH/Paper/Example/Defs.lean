module

public import SymPlGH.Statement.ConnectedBipartiteSides

/-!
# The twinned double of a real Hadamard matrix: definitions

The example of the introduction. For a real Hadamard matrix `H` of order `q`,
colours are triples `(shore, a, u)` with `a ∈ [q]` and a twin bit `u ∈ 𝔽₂`, and

  `B((a,u),(b,v)) = (-1)^(u+v) H(a,b)`,  `M(H) = [[0, B], [Bᵀ, 0]]`.

The value of `M(H)` on a connected plane graph is computed by the Euler
reduction: delete a pair of parallel edges; sum an isolated vertex, for a factor
`q`; sum a vertex of degree two, for a factor `q`, and identify its two
neighbours. Here `r` counts degree-two eliminations and `c` isolated vertices
summed. Graphs are the statement multigraphs of `PlanarCounting.Statement`: edge
occurrences with endpoints, loops and parallel edges allowed.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

variable {V E : Type}

/-- A real Hadamard matrix of order `q`: entries `±1` and `H Hᵀ = q I`. -/
structure IsRealHadamard {q : ℕ} (H : Matrix (Fin q) (Fin q) ℤ) : Prop where
  entry : ∀ a b, H a b = 1 ∨ H a b = -1
  mul_transpose : H * H.transpose = (q : ℤ) • (1 : Matrix (Fin q) (Fin q) ℤ)

/-- Colours of the twinned double: a shore, a row or column index of `H`, and a
twin bit. -/
abbrev Colour (q : ℕ) := Bool × Fin q × Bool

/-- The twinned double `M(H)`: zero within a shore; between the shores the
entry `(-1)^(u+v) H(a,b)`, with `a` the index on the shore `false`. It is the
bipartite double of `B((a,u),(b,v)) = (-1)^(u+v) H(a,b)`. -/
def twinnedDouble {q : ℕ} (H : Matrix (Fin q) (Fin q) ℤ) :
    Matrix (Colour q) (Colour q) ℤ :=
  fun x y =>
    if x.1 = y.1 then 0
    else (-1) ^ (x.2.2.toNat + y.2.2.toNat) *
      (if x.1 = false then H x.2.1 y.2.1 else H y.2.1 x.2.1)

/-- The partition function `Z_M(G) = ∑_σ ∏_e M(σ(src e), σ(dst e))`: one
matrix factor per edge occurrence. -/
def partitionFunction [Fintype V] [DecidableEq V] [Fintype E]
    {C R : Type} [Fintype C] [CommRing R]
    (G : MultiGraph V E) (M : Matrix C C R) : R :=
  ∑ σ : V → C, ∏ e, M (σ (G.src e)) (σ (G.dst e))

/-- The degree of a vertex: endpoint incidences of edge occurrences, so a loop
counts twice. -/
def degree [Fintype E] [DecidableEq V] (G : MultiGraph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e => G.src e = v).card +
    (Finset.univ.filter fun e => G.dst e = v).card

/-- A bipartite multigraph: one with a proper shore assignment. -/
def Bipartite (G : MultiGraph V E) : Prop :=
  ∃ side : V → Bool, G.ProperSide side

/-- The edge occurrence `e` joins `x` and `y`, in either direction. -/
def Joins (G : MultiGraph V E) (e : E) (x y : V) : Prop :=
  (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

/-- Delete two edge occurrences. -/
def deleteTwo (G : MultiGraph V E) (e f : E) :
    MultiGraph V {x : E // x ≠ e ∧ x ≠ f} where
  src x := G.src x.1
  dst x := G.dst x.1

/-- Delete a vertex that no edge occurrence meets. -/
def deleteVertex (G : MultiGraph V E) (z : V)
    (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) :
    MultiGraph {x : V // x ≠ z} E where
  src e := ⟨G.src e, (hz e).1⟩
  dst e := ⟨G.dst e, (hz e).2⟩

open Classical in
/-- The vertex of the merged graph that represents `x ≠ z`: `v` is identified
with `u`, every other vertex is kept. -/
noncomputable def mergeVertex {z u v : V} (hu : u ≠ z) (huv : u ≠ v)
    (x : V) (hx : x ≠ z) : {x : V // x ≠ z ∧ x ≠ v} :=
  if h : x = v then ⟨u, hu, huv⟩ else ⟨x, hx, h⟩

/-- The degree-two elimination at `z`, whose only edge occurrences are `e₁`
and `e₂`, to the distinct neighbours `u` and `v`: delete `z`, `e₁`, `e₂`, and
identify `v` with `u`. -/
noncomputable def mergeAt (G : MultiGraph V E) {z u v : V} {e₁ e₂ : E}
    (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
    (hu : u ≠ z) (huv : u ≠ v) :
    MultiGraph {x : V // x ≠ z ∧ x ≠ v} {e : E // e ≠ e₁ ∧ e ≠ e₂} where
  src e := mergeVertex hu huv (G.src e.1) fun h =>
    (hinc e.1 (Or.inl h)).elim e.2.1 e.2.2
  dst e := mergeVertex hu huv (G.dst e.1) fun h =>
    (hinc e.1 (Or.inr h)).elim e.2.1 e.2.2

/-- A run of the Euler reduction ending at the empty graph, with `r`
degree-two eliminations and `c` isolated vertices summed. The rules may be
applied in any order:
* delete two distinct edge occurrences with the same endpoints;
* delete an isolated vertex (`c` counts these);
* at a vertex `z` whose only edge occurrences are `e₁`, to `u`, and `e₂`, to
  `v`, with `z`, `u`, `v` distinct, delete `z` and identify `v` with `u`
  (`r` counts these). -/
inductive EulerReduction : {V E : Type} → MultiGraph V E → ℕ → ℕ → Prop
  | empty {V E : Type} (G : MultiGraph V E) (hV : IsEmpty V) :
      EulerReduction G 0 0
  | parallel {V E : Type} (G : MultiGraph V E) (e f : E) (hef : e ≠ f)
      (hsame : Joins G f (G.src e) (G.dst e)) {r c : ℕ} :
      EulerReduction (deleteTwo G e f) r c → EulerReduction G r c
  | isolated {V E : Type} (G : MultiGraph V E) (z : V)
      (hz : ∀ e, G.src e ≠ z ∧ G.dst e ≠ z) {r c : ℕ} :
      EulerReduction (deleteVertex G z hz) r c → EulerReduction G r (c + 1)
  | degreeTwo {V E : Type} (G : MultiGraph V E) (z u v : V) (e₁ e₂ : E)
      (h₁ : Joins G e₁ z u) (h₂ : Joins G e₂ z v)
      (hinc : ∀ e, (G.src e = z ∨ G.dst e = z) → e = e₁ ∨ e = e₂)
      (hu : u ≠ z) (hv : v ≠ z) (huv : u ≠ v) {r c : ℕ} :
      EulerReduction (mergeAt G hinc hu huv) r c →
        EulerReduction G (r + 1) c

end SymPlGH.Paper.Example
