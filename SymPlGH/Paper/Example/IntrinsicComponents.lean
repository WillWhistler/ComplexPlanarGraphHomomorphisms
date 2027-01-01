module

public import SymPlGH.Paper.Example.Intrinsic

/-!
# The intrinsic value of the example over the connected components

A vertex labelling that every edge occurrence respects splits a multigraph into the parts
with one label each. Sums over colourings of products of edge factors are multiplicative
over such a split; in particular the partition function and the one-side sum are. By the
Sylvester case, `|V| - ρ` is additive: it is the sum over the parts of their own
`|V| - ρ`, with `ρ` the rank over `𝔽₂` of the biadjacency matrix.

Labelling each vertex by the set of vertices it reaches gives the connected components.
For a real Hadamard matrix `H` of order `q` and a plane multigraph `G`, bipartite with
all degrees even, `Z_{M(H)}(G)` is the product over the components of
`2^(n_k+1) q^(n_k - ρ_k)`, and `n - ρ = ∑_k (n_k - ρ_k)`.
-/

@[expose] public section

namespace SymPlGH.Paper.Example

open PlanarCounting.Statement

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {K : Type} [Fintype K] [DecidableEq K]

/-- The part of `G` with label `k`, for a vertex labelling `κ` that every edge occurrence
respects: the vertices with label `k` and the edge occurrences between them. -/
def restrictLabel (G : MultiGraph V E) (κ : V → K)
    (hκ : ∀ e, κ (G.src e) = κ (G.dst e)) (k : K) :
    MultiGraph {v // κ v = k} {e // κ (G.src e) = k} where
  src e := ⟨G.src e.1, e.2⟩
  dst e := ⟨G.dst e.1, (hκ e.1).symm.trans e.2⟩

/-- Colourings split into their restrictions to the label classes. -/
def labelSplit (κ : V → K) (C : Type) : (V → C) ≃ ((k : K) → {v // κ v = k} → C) where
  toFun σ _ v := σ v.1
  invFun τ v := τ (κ v) ⟨v, rfl⟩
  left_inv _ := rfl
  right_inv τ := by
    funext k v
    obtain ⟨v, rfl⟩ := v
    rfl

/-- Sums over colourings of products of edge factors are multiplicative over a labelling
that every edge occurrence respects. The factor of an edge may depend on its endpoints
and on their colours. -/
theorem sum_prod_edges_eq_prod_label {C R : Type} [Fintype C] [CommRing R]
    (G : MultiGraph V E) (κ : V → K) (hκ : ∀ e, κ (G.src e) = κ (G.dst e))
    (F : V → V → C → C → R) :
    ∑ σ : V → C, ∏ e, F (G.src e) (G.dst e) (σ (G.src e)) (σ (G.dst e)) =
      ∏ k, ∑ τ : {v // κ v = k} → C, ∏ e : {e // κ (G.src e) = k},
        F (G.src e.1) (G.dst e.1) (τ ((restrictLabel G κ hκ k).src e))
          (τ ((restrictLabel G κ hκ k).dst e)) := by
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (labelSplit κ C) _ _ fun σ => ?_
  exact (Fintype.prod_fiberwise (fun e => κ (G.src e)) _).symm

/-- The partition function is the product of the partition functions of the label
classes. -/
theorem partitionFunction_eq_prod_label {C R : Type} [Fintype C] [CommRing R]
    (G : MultiGraph V E) (κ : V → K) (hκ : ∀ e, κ (G.src e) = κ (G.dst e))
    (M : Matrix C C R) :
    partitionFunction G M = ∏ k, partitionFunction (restrictLabel G κ hκ k) M :=
  sum_prod_edges_eq_prod_label G κ hκ fun _ _ c d => M c d

/-- The one-side sum is the product of the one-side sums of the label classes. -/
theorem sidedValue_eq_prod_label {q : ℕ} (G : MultiGraph V E) (κ : V → K)
    (hκ : ∀ e, κ (G.src e) = κ (G.dst e)) (H : Matrix (Fin q) (Fin q) ℤ)
    (side : V → Bool) :
    sidedValue G H side =
      ∏ k, sidedValue (restrictLabel G κ hκ k) H (fun v => side v.1) :=
  sum_prod_edges_eq_prod_label G κ hκ fun x _ c d =>
    if side x = false then H c d else H d c

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype K] [DecidableEq K] in
theorem properSide_restrictLabel {G : MultiGraph V E} {κ : V → K}
    {hκ : ∀ e, κ (G.src e) = κ (G.dst e)} {side : V → Bool} (hside : G.ProperSide side)
    (k : K) : (restrictLabel G κ hκ k).ProperSide fun v => side v.1 :=
  fun e => hside e.1

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype K] [DecidableEq K] in
theorem isPlane_restrictLabel {G : MultiGraph V E} (hplane : G.IsPlane) (κ : V → K)
    (hκ : ∀ e, κ (G.src e) = κ (G.dst e)) (k : K) :
    (restrictLabel G κ hκ k).IsPlane :=
  hplane.of_injectiveGraphMap Subtype.val Subtype.val Subtype.val_injective
    Subtype.val_injective (fun _ => rfl) (fun _ => rfl)

omit [Fintype V] [DecidableEq V] [Fintype K] in
/-- Edge occurrences of a label class satisfying `p` are the edge occurrences of `G`
satisfying `p`, when `p` forces the label. -/
theorem card_filter_restrict {κ : V → K} {G : MultiGraph V E} {k : K} (p : E → Prop)
    [DecidablePred p] (hp : ∀ e, p e → κ (G.src e) = k) :
    (Finset.univ.filter fun e : {e // κ (G.src e) = k} => p e.1).card =
      (Finset.univ.filter p).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hp y.1 y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [Fintype V] [Fintype K] in
theorem degree_restrictLabel (G : MultiGraph V E) (κ : V → K)
    (hκ : ∀ e, κ (G.src e) = κ (G.dst e)) (k : K) (v : {v // κ v = k}) :
    degree (restrictLabel G κ hκ k) v = degree G v.1 := by
  unfold degree
  have hs : (Finset.univ.filter fun e => (restrictLabel G κ hκ k).src e = v) =
      Finset.univ.filter fun e : {e // κ (G.src e) = k} => G.src e.1 = v.1 :=
    Finset.filter_congr fun e _ => Subtype.ext_iff
  have hd : (Finset.univ.filter fun e => (restrictLabel G κ hκ k).dst e = v) =
      Finset.univ.filter fun e : {e // κ (G.src e) = k} => G.dst e.1 = v.1 :=
    Finset.filter_congr fun e _ => Subtype.ext_iff
  rw [hs, hd, card_filter_restrict (fun e => G.src e = v.1) fun e he => he ▸ v.2,
    card_filter_restrict (fun e => G.dst e = v.1) fun e he => (hκ e).trans (he ▸ v.2)]

/-- **`|V| - ρ` is additive over a labelling** that every edge occurrence respects: it is
the sum over the label classes of their own `|V| - ρ`, with `ρ` the rank over `𝔽₂` of
the biadjacency matrix. -/
theorem card_sub_rank_eq_sum_label {G : MultiGraph V E} (κ : V → K)
    (hκ : ∀ e, κ (G.src e) = κ (G.dst e)) {side : V → Bool} (hside : G.ProperSide side) :
    Fintype.card V - (biadjacency G side).rank =
      ∑ k, (Fintype.card {v // κ v = k} -
        (biadjacency (restrictLabel G κ hκ k) fun v => side v.1).rank) := by
  have h := sidedValue_eq_prod_label G κ hκ sylvesterTwo side
  rw [sidedValue_sylvesterTwo hside, Finset.prod_congr rfl fun k _ =>
    sidedValue_sylvesterTwo (properSide_restrictLabel (hκ := hκ) hside k),
    Finset.prod_pow_eq_pow_sum] at h
  exact Nat.pow_right_injective le_rfl (by exact_mod_cast h)

omit [Fintype V] [DecidableEq V] [Fintype E] [Fintype K] [DecidableEq K] in
theorem partitionFunction_of_isEmpty {V' E' C R : Type} [Fintype V'] [DecidableEq V']
    [Fintype E'] [Fintype C] [CommRing R] [IsEmpty V'] (G : MultiGraph V' E')
    (M : Matrix C C R) : partitionFunction G M = 1 := by
  have : IsEmpty E' := ⟨fun e => isEmptyElim (G.src e)⟩
  simp [partitionFunction]

/-- **The twinned double over a labelling by connected parts.** Let `H` be a real
Hadamard matrix of order `q`, `G` a plane multigraph with all degrees even and a proper
shore assignment `side`, and `κ` a vertex labelling that every edge occurrence respects,
with each label class connected. Then `Z_{M(H)}(G)` is the product, over the labels in
use, of the values `2^(n_k+1) q^(n_k - ρ_k)` of the classes, with `n_k` the number of
vertices and `ρ_k` the rank over `𝔽₂` of the biadjacency matrix of the class. -/
theorem partitionFunction_twinnedDouble_eq_prod_label {q : ℕ}
    {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H) {G : MultiGraph V E}
    (hplane : G.IsPlane) (κ : V → K) (hκ : ∀ e, κ (G.src e) = κ (G.dst e))
    (hconn : ∀ k, (restrictLabel G κ hκ k).Preconnected)
    {side : V → Bool} (hside : G.ProperSide side) (heven : ∀ v, Even (degree G v)) :
    partitionFunction G (twinnedDouble H) =
      ∏ k ∈ Finset.univ.image κ,
        2 ^ (Fintype.card {v // κ v = k} + 1) * (q : ℤ) ^ (Fintype.card {v // κ v = k} -
          (biadjacency (restrictLabel G κ hκ k) fun v => side v.1).rank) := by
  rw [partitionFunction_eq_prod_label G κ hκ, ← Finset.prod_subset
    (Finset.subset_univ (Finset.univ.image κ)) fun k _ hk => ?_]
  · refine Finset.prod_congr rfl fun k hk => ?_
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hk
    have : Nonempty {v // κ v = k} := ⟨⟨v, hv⟩⟩
    exact (twinnedDouble_value_rank hH (isPlane_restrictLabel hplane κ hκ k) (hconn k)).1
      _ (properSide_restrictLabel hside k)
      fun w => (degree_restrictLabel G κ hκ k w).symm ▸ heven w.1
  · have : IsEmpty {v // κ v = k} :=
      ⟨fun v => hk (Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, v.2⟩)⟩
    exact partitionFunction_of_isEmpty _ _

section Components

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- One step along an edge occurrence, read in the other direction. -/
theorem edgeStep_symm {G : MultiGraph V E} {u v : V} (h : G.EdgeStep u v) :
    G.EdgeStep v u := by
  obtain ⟨e, h | h⟩ := h
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem reach_symm {G : MultiGraph V E} {u v : V}
    (h : Relation.ReflTransGen G.EdgeStep u v) : Relation.ReflTransGen G.EdgeStep v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head (edgeStep_symm hstep) ih

omit [DecidableEq V] [Fintype E] in
open Classical in
/-- The connected component of a vertex: the set of vertices it reaches. -/
noncomputable def componentLabel (G : MultiGraph V E) (v : V) : Finset V :=
  Finset.univ.filter fun u => Relation.ReflTransGen G.EdgeStep v u

omit [DecidableEq V] [Fintype E] in
theorem mem_componentLabel {G : MultiGraph V E} {v u : V} :
    u ∈ componentLabel G v ↔ Relation.ReflTransGen G.EdgeStep v u := by
  classical
  simp [componentLabel]

omit [DecidableEq V] [Fintype E] in
theorem componentLabel_eq_of_reach {G : MultiGraph V E} {u v : V}
    (h : Relation.ReflTransGen G.EdgeStep u v) : componentLabel G u = componentLabel G v := by
  ext w
  rw [mem_componentLabel, mem_componentLabel]
  exact ⟨fun h' => (reach_symm h).trans h', fun h' => h.trans h'⟩

omit [DecidableEq V] [Fintype E] in
theorem componentLabel_edge (G : MultiGraph V E) (e : E) :
    componentLabel G (G.src e) = componentLabel G (G.dst e) :=
  componentLabel_eq_of_reach (.single ⟨e, Or.inl ⟨rfl, rfl⟩⟩)

omit [DecidableEq V] [Fintype E] in
/-- Each connected component, as a multigraph, is connected. -/
theorem preconnected_component (G : MultiGraph V E) (k : Finset V) :
    (restrictLabel G (componentLabel G) (componentLabel_edge G) k).Preconnected := by
  have hlift : ∀ (u : {v // componentLabel G v = k}) (w : V),
      Relation.ReflTransGen G.EdgeStep u.1 w → ∀ hw : componentLabel G w = k,
        Relation.ReflTransGen
          (restrictLabel G (componentLabel G) (componentLabel_edge G) k).EdgeStep
          u ⟨w, hw⟩ := by
    intro u w h
    induction h with
    | refl => intro _; exact .refl
    | @tail w' w hpath hstep ih =>
      intro hw
      have hw' : componentLabel G w' = k :=
        (componentLabel_eq_of_reach (.single hstep)).trans hw
      refine (ih hw').tail ?_
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hstep
      · exact ⟨⟨e, h1 ▸ hw'⟩, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
      · exact ⟨⟨e, h1 ▸ hw⟩, Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
  intro u v
  obtain ⟨v, hv⟩ := v
  have hmem : v ∈ componentLabel G u.1 := by
    rw [u.2, ← hv, mem_componentLabel]
  exact hlift u v (mem_componentLabel.mp hmem) hv

/-- **The introduction's example on a graph that need not be connected.** Let `H` be a
real Hadamard matrix of order `q` and `G` a plane multigraph with `n` vertices, all degrees
even, and a proper shore assignment `side`. Then `Z_{M(H)}(G)` is the product, over the
connected components `G_k` of `G`, of their values `2^(n_k+1) q^(n_k - ρ_k)`, with `n_k`
the number of vertices of `G_k` and `ρ_k` the rank over `𝔽₂` of its biadjacency matrix;
and `n - ρ = ∑_k (n_k - ρ_k)` for the biadjacency matrix of `G`. -/
theorem partitionFunction_twinnedDouble_eq_prod_components {q : ℕ}
    {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H) {G : MultiGraph V E}
    (hplane : G.IsPlane) {side : V → Bool} (hside : G.ProperSide side)
    (heven : ∀ v, Even (degree G v)) :
    partitionFunction G (twinnedDouble H) =
        ∏ k ∈ Finset.univ.image (componentLabel G),
          2 ^ (Fintype.card {v // componentLabel G v = k} + 1) *
            (q : ℤ) ^ (Fintype.card {v // componentLabel G v = k} -
              (biadjacency (restrictLabel G (componentLabel G) (componentLabel_edge G) k)
                fun v => side v.1).rank) ∧
      Fintype.card V - (biadjacency G side).rank =
        ∑ k ∈ Finset.univ.image (componentLabel G),
          (Fintype.card {v // componentLabel G v = k} -
            (biadjacency (restrictLabel G (componentLabel G) (componentLabel_edge G) k)
              fun v => side v.1).rank) := by
  refine ⟨partitionFunction_twinnedDouble_eq_prod_label hH hplane _ _
    (preconnected_component G) hside heven, ?_⟩
  rw [card_sub_rank_eq_sum_label _ (componentLabel_edge G) hside, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.image (componentLabel G))) fun k _ hk => ?_]
  have : IsEmpty {v // componentLabel G v = k} :=
    ⟨fun v => hk (Finset.mem_image.mpr ⟨v.1, Finset.mem_univ _, v.2⟩)⟩
  rw [Fintype.card_eq_zero, Nat.zero_sub]

end Components

end SymPlGH.Paper.Example
