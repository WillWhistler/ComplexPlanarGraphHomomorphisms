module

public import SymPlGH.Paper.Witnesses.Tree
public import PlanarHom.PlanarityLRRealizationGermPieces

/-!
# Pinned values on a tree: the leaf step

Proofs of the statements of `Tree`. Removing a leaf multiplies its message into the weight of its
neighbour without changing the weighted value: the colour of the leaf enters only through its own
weight and the entry of its edge, so it can be summed first. A connected multigraph with at least
two vertices and one edge fewer than vertices has a leaf, by the degree sum, and removing the leaf
leaves again a connected multigraph with one edge fewer than vertices.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn

/-- **The leaf step** (Section 48). -/
theorem leafStep : LeafStep := by
  intro V E K _ _ _ _ _ q G M w v u e hv huv hends hM
  unfold vertexWeightedSum
  set S := Equiv.funSplitAt v (Fin q)
  rw [← S.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  set u' : {x : V // x ≠ v} := ⟨u, huv⟩
  have hgv : ∀ c, S.symm (c, τ) v = c := by
    intro c; simp [S, Equiv.funSplitAt, Equiv.piSplitAt]
  have hgx : ∀ c x (h : x ≠ v), S.symm (c, τ) x = τ ⟨x, h⟩ := by
    intro c x h; simp [S, Equiv.funSplitAt, Equiv.piSplitAt, h]
  -- the vertex weights
  have hW : ∀ c, ∏ x, w x (S.symm (c, τ) x) = w v c * ∏ x : {x : V // x ≠ v}, w x.1 (τ x) := by
    intro c
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ v, hgv]
    congr 1
    exact Finset.prod_congr rfl fun x _ => by rw [hgx c x.1 x.2]
  -- the edge entries
  have hE : ∀ c, ∏ f, M (S.symm (c, τ) (G.src f)) (S.symm (c, τ) (G.dst f)) =
      M (τ u') c * ∏ f : {f : E // f ≠ e},
        M (τ ⟨G.src f.1, (hv f.1 f.2).1⟩) (τ ⟨G.dst f.1, (hv f.1 f.2).2⟩) := by
    intro c
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ e]
    congr 1
    · rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hgv, hgx c u huv, hM]
      · rw [h1, h2, hgv, hgx c u huv]
    · exact Finset.prod_congr rfl fun f _ => by
        rw [hgx c _ (hv f.1 f.2).1, hgx c _ (hv f.1 f.2).2]
  -- the new weights
  have hP : ∏ x : {x : V // x ≠ v}, peelWeights M w v u x (τ x) =
      (∏ x : {x : V // x ≠ v}, w x.1 (τ x)) * ∑ y, M (τ u') y * w v y := by
    have : ∀ x : {x : V // x ≠ v}, peelWeights M w v u x (τ x) =
        w x.1 (τ x) * (if x = u' then ∑ y, M (τ x) y * w v y else 1) := by
      intro x
      unfold peelWeights
      by_cases hx : x.1 = u
      · have hx' : x = u' := Subtype.ext hx
        rw [ite_eq_left hx, ite_eq_left hx', hx]
      · have hx' : x ≠ u' := fun h => hx (congrArg Subtype.val h)
        rw [ite_eq_right hx, ite_eq_right hx', mul_one]
    rw [Finset.prod_congr rfl fun x _ => this x, Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  simp only [hW, hE]
  change _ = (∏ x : {x : V // x ≠ v}, peelWeights M w v u x (τ x)) * _
  rw [hP, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  simp only [peelLeaf]
  ring

section Degrees

variable {V E : Type*} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph V E)

/-- The darts leaving a vertex. -/
noncomputable def dartsAt (v : V) : Finset (Dart E) := by
  classical exact Finset.univ.filter fun a => (G.dartPair a).1 = v

omit [Fintype V] in
theorem mem_dartsAt (v : V) (a : Dart E) : a ∈ dartsAt G v ↔ (G.dartPair a).1 = v := by
  classical
  unfold dartsAt
  simp

/-- The degree sum: every edge occurrence has two darts. -/
theorem sum_card_dartsAt : ∑ v, (dartsAt G v).card = 2 * Fintype.card E := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Dart E)))
      (t := Finset.univ)
    (f := fun a => (G.dartPair a).1) (fun a _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h
  rw [mul_comm, h]
  apply Finset.sum_congr rfl
  intro v _
  congr 1

omit [Fintype V] in
/-- A vertex without darts is joined to no other vertex. -/
theorem eq_of_componentSetoid_of_dartsAt_empty {v : V} (hv : dartsAt G v = ∅) {x y : V}
    (h : G.componentSetoid Finset.univ x y) : (x = v ↔ y = v) := by
  have hno : ∀ a : Dart E, (G.dartPair a).1 ≠ v := by
    intro a ha
    have : a ∈ dartsAt G v := (mem_dartsAt G v a).mpr ha
    rw [hv] at this
    exact Finset.notMem_empty a this
  induction h with
  | rel x y h =>
    obtain ⟨f, -, rfl, rfl⟩ := h
    have h1 := hno (f, true)
    have h2 := hno (f, false)
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  | refl => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Degrees

/-- **Trees have leaves.** -/
theorem tree_has_leaf : TreeHasLeaf := by
  intro V E _ _ G hconn hV hE
  classical
  have hsum := sum_card_dartsAt G
  -- some vertex has at most one dart
  obtain ⟨v, hv⟩ : ∃ v, (dartsAt G v).card ≤ 1 := by
    by_contra h
    push Not at h
    have : ∑ _v : V, 2 ≤ ∑ v, (dartsAt G v).card := Finset.sum_le_sum fun v _ => h v
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    omega
  -- and at least one, since it is joined to another vertex
  have hpos : (dartsAt G v).card ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    have := (eq_of_componentSetoid_of_dartsAt_empty G (Finset.card_eq_zero.mp h0) (hconn v w)).mp
        rfl
    exact hw this
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (dartsAt G v).card = 1)
  have honly : ∀ b : Dart E, (G.dartPair b).1 = v ↔ b = a := by
    intro b
    rw [← mem_dartsAt, ha, Finset.mem_singleton]
  have hav : (G.dartPair a).1 = v := (honly a).mpr rfl
  obtain ⟨e, s⟩ := a
  refine ⟨v, (G.dartPair (e, s)).2, e, ?_, ?_, ?_⟩
  · -- the reverse dart leaves the other end
    intro h
    have : (G.dartPair (e, !s)).1 = v := by cases s <;> simpa [MultiGraph.dartPair] using h
    have := (honly _).mp this
    cases s <;> simp at this
  · cases s
    · right
      exact ⟨rfl, hav⟩
    · left
      exact ⟨hav, rfl⟩
  · intro f hf
    constructor
    · intro h
      have := (honly (f, true)).mp (by simpa [MultiGraph.dartPair] using h)
      exact hf (congrArg Prod.fst this)
    · intro h
      have := (honly (f, false)).mp (by simpa [MultiGraph.dartPair] using h)
      exact hf (congrArg Prod.fst this)

/-- **Removing a leaf leaves a tree**: the peeled graph is connected and has one edge fewer than
vertices. -/
def PeelLeafTree : Prop :=
  ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PlanarHom.MultiGraph V E) (v u : V) (e : E) (hv : ∀ f, f ≠ e → G.src f ≠ v ∧ G.dst f ≠ v),
    u ≠ v → ((G.src e = v ∧ G.dst e = u) ∨ (G.src e = u ∧ G.dst e = v)) →
    (∀ x y, G.componentSetoid Finset.univ x y) → Fintype.card E + 1 = Fintype.card V →
    (∀ x y, (peelLeaf G v e hv).componentSetoid Finset.univ x y) ∧
      Fintype.card {f : E // f ≠ e} + 1 = Fintype.card {x : V // x ≠ v}

theorem peel_leaf_tree : PeelLeafTree := by
  intro V E _ _ _ _ G v u e hv huv hends hconn hcard
  refine ⟨?_, ?_⟩
  · -- send the leaf to its neighbour
    let π : V → {x : V // x ≠ v} := fun x => if h : x = v then ⟨u, huv⟩ else ⟨x, h⟩
    have hπ : ∀ x : {x : V // x ≠ v}, π x.1 = x := fun x => by simp [π, x.2]
    have hmap : ∀ x y, G.componentSetoid Finset.univ x y →
        (peelLeaf G v e hv).componentSetoid Finset.univ (π x) (π y) := by
      intro x y h
      induction h with
      | rel x y h =>
        obtain ⟨f, -, rfl, rfl⟩ := h
        by_cases hf : f = e
        · subst hf
          have : π (G.src f) = π (G.dst f) := by
            rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; simp [π, huv]
            · rw [h1, h2]; simp [π, huv]
          rw [this]
        · have h1 : π (G.src f) = ⟨G.src f, (hv f hf).1⟩ := by simp [π, (hv f hf).1]
          have h2 : π (G.dst f) = ⟨G.dst f, (hv f hf).2⟩ := by simp [π, (hv f hf).2]
          rw [h1, h2]
          exact Relation.EqvGen.rel _ _ ⟨⟨f, hf⟩, Finset.mem_univ _, rfl, rfl⟩
      | refl => exact Setoid.refl' _ _
      | symm x y _ ih => exact Setoid.symm' _ ih
      | trans x y z _ _ ih₁ ih₂ => exact Setoid.trans' _ ih₁ ih₂
    intro x y
    have := hmap x.1 y.1 (hconn x.1 y.1)
    rwa [hπ, hπ] at this
  · simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e⟩
    omega

end SymPlGH.Paper.Witnesses
