module

public import SymPlGH.Hardness.Sorted.ShoreContract
public import SymPlGH.Hardness.Sorted.PlanarClassQuotient
public import PlanarHom.MixedPlanarCode

/-!
# The rewritten graphs are plane

* The piece rewrite (`relabel`) keeps every vertex and replaces every edge by
  a number of parallel copies with the same ends (one for a placed or an
  identity edge, `p` for a power edge, none for a zero edge). Its underlying
  graph is an occurrence replication of the original one, plane by
  `Planar.replicateOccurrences` (`relabel_planarValid`).
* The contraction of the identity edges (`contract`) is the quotient by the
  classes of the identity edges keeping the other edges, plane by
  `planar_quotient_of_classes` (`contract_planarValid`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.ShoreRewrite

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.GraphComponentCode
open scoped Classical

variable {a b : ℕ}

/-- The number of copies of an edge in the rewrite. -/
def copyCount (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2) (e : ℕ × (ℕ × ℕ)) : ℕ :=
  (rewriteEdge kind τ e).length

/-- The rewrite of an edge consists of copies with the same ends. -/
theorem rewriteEdge_ends (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2)
    (e : ℕ × (ℕ × ℕ)) :
    (rewriteEdge kind τ e).map (fun x => (x.1, x.2.1)) =
      List.replicate (copyCount kind τ e) (e.1, e.2.1) := by
  unfold copyCount rewriteEdge
  split_ifs
  · split <;> simp [List.map_replicate]
  · simp

/-- The edges of the original graph, each repeated as often as in the rewrite. -/
def replicated (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2) (g : MixedCode) :
    MixedCode :=
  ⟨g.vertices, g.edges.flatMap (fun e => List.replicate (copyCount kind τ e) e), g.unaries⟩

/-- The replicated graph and the rewritten graph have the same underlying graph. -/
theorem replicated_underlying (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2)
    (g : MixedCode) : (replicated kind τ g).underlying = (relabel kind τ g).underlying := by
  simp only [underlying, replicated, relabel, List.map_flatMap, rewriteEdge_ends,
    List.map_replicate]

/-- The replicated graph of a valid graph is valid. -/
theorem replicated_valid (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2)
    {g : MixedCode} {u : ℕ} (hg : g.Valid b u) : (replicated kind τ g).Valid b u := by
  refine ⟨fun e he => ?_, hg.2⟩
  obtain ⟨e₀, he₀, hrep⟩ := List.mem_flatMap.mp he
  obtain ⟨-, h⟩ := List.mem_replicate.mp hrep
  rw [h]
  exact hg.1 e₀ he₀

/-- The replicated graph is an occurrence replication. -/
def replicatedIncidenceEquiv (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2)
    {g : MixedCode} {u : ℕ} (hg : g.Valid b u) :
    MultiGraph.IncidenceEquiv
      ((g.toMultiGraph hg).replicateOccurrences (fun e => copyCount kind τ (g.edges.get e)))
      ((replicated kind τ g).toMultiGraph (replicated_valid kind τ hg)) where
  vertex := Equiv.refl _
  edge := (ReplicationIndex.replicateEquiv g.edges (copyCount kind τ)).symm
  src_eq p := by
    apply Fin.ext
    change ((g.edges.flatMap (fun e => List.replicate (copyCount kind τ e) e)).get
      ((ReplicationIndex.replicateEquiv g.edges (copyCount kind τ)).symm p)).1 = _
    rw [ReplicationIndex.get_replicateEquiv, Equiv.apply_symm_apply]
    rfl
  dst_eq p := by
    apply Fin.ext
    change ((g.edges.flatMap (fun e => List.replicate (copyCount kind τ e) e)).get
      ((ReplicationIndex.replicateEquiv g.edges (copyCount kind τ)).symm p)).2.1 = _
    rw [ReplicationIndex.get_replicateEquiv, Equiv.apply_symm_apply]
    rfl

/-- **The piece rewrite of a plane graph is plane.** -/
theorem relabel_planarValid (kind : Fin b → Fin 2 → Fin 2 → PieceKind a) (τ : ℕ → Fin 2)
    {g : MixedCode} {u : ℕ} (hg : g.PlanarValid b u) : (relabel kind τ g).PlanarValid (a + 1) u := by
  refine ⟨relabel_valid kind τ hg.1, ?_⟩
  rw [← replicated_underlying]
  have hrep : (replicated kind τ g).PlanarValid b u := by
    rw [planarValid_iff _ (replicated_valid kind τ hg.1)]
    refine (replicatedIncidenceEquiv kind τ hg.1).planar_iff.mp ?_
    exact MultiGraph.Planar.replicateOccurrences ((planarValid_iff g hg.1).mp hg) _
  exact hrep.2

section Contract

variable {g : MixedCode} {u : ℕ} (hg : g.Valid (a + 1) u)

/-- The identity edges as a predicate on edge occurrences. -/
def IdEdge (a : ℕ) (g : MixedCode) (i : Fin g.edges.length) : Prop := (g.edges.get i).2.2 = a

include hg in
/-- Reachability by identity edges gives an identity-edge connection in the multigraph. -/
theorem reach_eqvGen {x : ℕ} (hx : x < g.vertices) {y : ℕ} (h : Reach (idCode a g).edges x y)
    (hy : y < g.vertices) :
    Relation.EqvGen ((g.toMultiGraph hg).SJoin (IdEdge a g)) ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | @tail b c _ hadj ih =>
    obtain ⟨_, e, he, hbc⟩ := hadj
    obtain ⟨he, hl⟩ := List.mem_filter.mp he
    have hv := hg.1 e he
    obtain ⟨i, rfl⟩ := List.get_of_mem he
    have hS : IdEdge a g i := by simpa [IdEdge] using hl
    rcases hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      exact (ih hv.1).trans _ _ _ (Relation.EqvGen.rel _ _ ⟨i, hS, rfl, rfl⟩)
    · subst h1 h2
      exact (ih hv.2.1).trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨i, hS, rfl, rfl⟩))

include hg in
/-- An identity-edge connection in the multigraph gives reachability by identity edges. -/
theorem eqvGen_reach {x y : Fin g.vertices}
    (h : Relation.EqvGen ((g.toMultiGraph hg).SJoin (IdEdge a g)) x y) :
    Reach (idCode a g).edges x y := by
  induction h with
  | rel x y hj =>
    obtain ⟨i, hS, rfl, rfl⟩ := hj
    exact edge_reach _ (g.edges.get i) (List.mem_filter.mpr ⟨List.get_mem _ _, by simpa [IdEdge] using hS⟩)
  | refl => exact Relation.ReflTransGen.refl
  | symm _ _ _ ih => exact reach_symm _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Contract

/-- **The contraction of the identity edges of a plane graph is plane.** -/
theorem contract_planarValid {g : MixedCode} (hg : g.PlanarValid (a + 1) 0) :
    (contract a g).PlanarValid a 0 := by
  have hv := hg.1
  let G := g.toMultiGraph hv
  have hG : G.Planar := (planarValid_iff g hv).mp hg
  let k := (parts (idCode a g)).length
  let q : Fin g.vertices → Fin k := fun v => ⟨classOf a g v, classOf_lt v.isLt⟩
  have hsurj : Function.Surjective q := fun c =>
    ⟨⟨classRep a g c, (classRep_spec c.isLt).1⟩, Fin.ext (classRep_spec c.isLt).2⟩
  have hq : ∀ x y, q x = q y ↔ Relation.EqvGen (G.SJoin (IdEdge a g)) x y := fun x y => by
    rw [Fin.ext_iff]
    change classOf a g x = classOf a g y ↔ _
    rw [classOf_eq_iff hv x.isLt y.isLt]
    exact ⟨fun h => reach_eqvGen hv x.isLt h y.isLt, fun h => eqvGen_reach hv h⟩
  let L := g.edges.filter (fun e => decide (e.2.2 ≠ a))
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (p := fun e => decide (e.2.2 ≠ a)) (l := g.edges))
  let keep : Fin L.length → Fin g.edges.length := f
  have hkeep : Function.Injective keep := f.injective
  have hkS : ∀ i, ¬ IdEdge a g (keep i) := fun i h => by
    have hmem := List.get_mem L i
    rw [hf i] at hmem
    have := (List.mem_filter.mp (show g.edges.get (keep i) ∈ L by
      rw [← hf i]; exact List.get_mem L i)).2
    simp only [decide_eq_true_eq] at this
    exact this h
  have hquot := MultiGraph.planar_quotient_of_classes _ G hG (IdEdge a g) le_rfl q hsurj hq keep hkeep hkS
  have hcv := contract_valid (a := a) hv
  rw [planarValid_iff _ hcv]
  let iso : MultiGraph.IncidenceEquiv (G.quotientGraph q keep) ((contract a g).toMultiGraph hcv) :=
    { vertex := Equiv.refl _
      edge := finCongr (List.length_map _).symm
      src_eq := fun i => by
        apply Fin.ext
        change ((L.map (fun e => (classOf a g e.1, (classOf a g e.2.1, e.2.2)))).get (finCongr (List.length_map _).symm i)).1 = classOf a g (g.edges.get (keep i)).1
        simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast, List.getElem_map]
        have := hf i
        simp only [List.get_eq_getElem] at this
        rw [show L[i.val] = g.edges[(keep i).val] from this]
      dst_eq := fun i => by
        apply Fin.ext
        change ((L.map (fun e => (classOf a g e.1, (classOf a g e.2.1, e.2.2)))).get (finCongr (List.length_map _).symm i)).2.1 =
          classOf a g (g.edges.get (keep i)).2.1
        simp only [List.get_eq_getElem, finCongr_apply, Fin.val_cast, List.getElem_map]
        have := hf i
        simp only [List.get_eq_getElem] at this
        rw [show L[i.val] = g.edges[(keep i).val] from this] }
  exact iso.planar_iff.mp hquot

end SymPlGH.Hardness.Sorted.ShoreRewrite
