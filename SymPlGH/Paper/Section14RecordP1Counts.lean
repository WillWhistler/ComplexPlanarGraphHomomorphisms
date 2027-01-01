module

public import SymPlGH.Paper.Section14RecordInterface

/-!
# The counts of the trees and of the readings (proof of Lemma 14.23, `Trees`)

A tree in normal form with `s` leaves has at most `s - 1` equality tensors and at most `2s - 1` legs between leaves
and equality tensors, the leg above the root included, each with at most one crossing; so it has at most `4s - 2`,
fewer than `4s`, nodes. If all trees of a record together have at most `2|G|` leaves, they have fewer than `8|G|`
nodes, and the trees have at most `|E| + |V| + |E|/2 ≤ 2|G|` leaves when the corner leaves number at most `|E|` and
the readout leaves at most `|V|` and one for each of at most `|E|/2` moves. When every item of a reading names a
side of a crossing or a readout leaf of the trees by its key, no two items alike, there are at most `10|G|` items.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

/-! ## Counts of one tree -/

mutual
/-- The equality tensors of a tree. -/
def RTree.equalities : RTree → ℕ
  | .equality cs => 1 + cs.equalities
  | .crossing _ _ _ c => c.equalities
  | .readout _ _ _ _ => 0
  | .corner _ => 0

/-- The equality tensors of a forest. -/
def RForest.equalities : RForest → ℕ
  | .nil => 0
  | .cons t rest => t.equalities + rest.equalities
end

mutual
/-- The keys of the crossings of a tree. -/
def RTree.crossingKeys : RTree → List ℕ
  | .equality cs => cs.crossingKeys
  | .crossing key _ _ c => key :: c.crossingKeys
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The keys of the crossings of a forest. -/
def RForest.crossingKeys : RForest → List ℕ
  | .nil => []
  | .cons t rest => t.crossingKeys ++ rest.crossingKeys
end

mutual
/-- The keys of the readout leaves of a tree. -/
def RTree.readoutKeys : RTree → List ℕ
  | .equality cs => cs.readoutKeys
  | .crossing _ _ _ c => c.readoutKeys
  | .readout key _ _ _ => [key]
  | .corner _ => []

/-- The keys of the readout leaves of a forest. -/
def RForest.readoutKeys : RForest → List ℕ
  | .nil => []
  | .cons t rest => t.readoutKeys ++ rest.readoutKeys
end

mutual
/-- The corner leaves of a tree. -/
def RTree.corners : RTree → ℕ
  | .equality cs => cs.corners
  | .crossing _ _ _ c => c.corners
  | .readout _ _ _ _ => 0
  | .corner _ => 1

/-- The corner leaves of a forest. -/
def RForest.corners : RForest → ℕ
  | .nil => 0
  | .cons t rest => t.corners + rest.corners
end

/-- The crossings of a tree. -/
def RTree.crossings (t : RTree) : ℕ := t.crossingKeys.length

/-- The readout leaves of a tree. -/
def RTree.readouts (t : RTree) : ℕ := t.readoutKeys.length

/-- **The legs of a tree between leaves and equality tensors**, the leg above the root included: one above every
equality tensor and every leaf. -/
def RTree.legs (t : RTree) : ℕ := t.equalities + t.leaves

/-- The root of a tree is not a crossing. -/
def RTree.NotCrossing : RTree → Prop
  | .crossing _ _ _ _ => False
  | _ => True

mutual
theorem RTree.nodes_eq : ∀ t : RTree, t.nodes = t.equalities + t.crossingKeys.length + t.leaves
  | .equality cs => by
      have := RForest.nodes_eq cs
      simp only [RTree.nodes, RTree.equalities, RTree.crossingKeys, RTree.leaves]; omega
  | .crossing _ _ _ c => by
      have := RTree.nodes_eq c
      simp only [RTree.nodes, RTree.equalities, RTree.crossingKeys, RTree.leaves, List.length_cons]; omega
  | .readout _ _ _ _ => by simp [RTree.nodes, RTree.equalities, RTree.crossingKeys, RTree.leaves]
  | .corner _ => by simp [RTree.nodes, RTree.equalities, RTree.crossingKeys, RTree.leaves]

theorem RForest.nodes_eq : ∀ cs : RForest, cs.nodes = cs.equalities + cs.crossingKeys.length + cs.leaves
  | .nil => by simp [RForest.nodes, RForest.equalities, RForest.crossingKeys, RForest.leaves]
  | .cons t rest => by
      have h1 := RTree.nodes_eq t
      have h2 := RForest.nodes_eq rest
      simp only [RForest.nodes, RForest.equalities, RForest.crossingKeys, RForest.leaves, List.length_append]
      omega
end

/-- The nodes of a tree are its equality tensors, its crossings and its leaves. -/
theorem RTree.nodes_eq_add (t : RTree) : t.nodes = t.equalities + t.crossings + t.leaves :=
  RTree.nodes_eq t

mutual
theorem RTree.leaves_eq : ∀ t : RTree, t.leaves = t.corners + t.readoutKeys.length
  | .equality cs => by
      have := RForest.leaves_eq cs
      simp only [RTree.leaves, RTree.corners, RTree.readoutKeys]; omega
  | .crossing _ _ _ c => by
      have := RTree.leaves_eq c
      simp only [RTree.leaves, RTree.corners, RTree.readoutKeys]; omega
  | .readout _ _ _ _ => by simp [RTree.leaves, RTree.corners, RTree.readoutKeys]
  | .corner _ => by simp [RTree.leaves, RTree.corners, RTree.readoutKeys]

theorem RForest.leaves_eq : ∀ cs : RForest, cs.leaves = cs.corners + cs.readoutKeys.length
  | .nil => by simp [RForest.leaves, RForest.corners, RForest.readoutKeys]
  | .cons t rest => by
      have h1 := RTree.leaves_eq t
      have h2 := RForest.leaves_eq rest
      simp only [RForest.leaves, RForest.corners, RForest.readoutKeys, List.length_append]
      omega
end

/-- The leaves of a tree are its corner leaves and its readout leaves. -/
theorem RTree.leaves_eq_add (t : RTree) : t.leaves = t.corners + t.readouts :=
  RTree.leaves_eq t

/-! ## The normal form -/

mutual
theorem RTree.equalities_add_one_le : ∀ t : RTree, t.Normal → t.equalities + 1 ≤ t.leaves
  | .equality cs, h => by
      have := RForest.equalities_add_length_le cs h.2.2
      have := h.1
      simp only [RTree.equalities, RTree.leaves]; omega
  | .crossing _ _ _ c, h => by
      have := RTree.equalities_add_one_le c h.2
      simpa only [RTree.equalities, RTree.leaves] using this
  | .readout _ _ _ _, _ => by simp [RTree.equalities, RTree.leaves]
  | .corner _, _ => by simp [RTree.equalities, RTree.leaves]

theorem RForest.equalities_add_length_le : ∀ cs : RForest, cs.Normal → cs.equalities + cs.length ≤ cs.leaves
  | .nil, _ => by simp [RForest.equalities, RForest.length, RForest.leaves]
  | .cons t rest, h => by
      have h1 := RTree.equalities_add_one_le t h.1
      have h2 := RForest.equalities_add_length_le rest h.2
      simp only [RForest.equalities, RForest.length, RForest.leaves]; omega
end

mutual
theorem RTree.crossings_le_aux : ∀ t : RTree, t.Normal →
    t.crossingKeys.length ≤ t.equalities + t.leaves ∧
      (t.NotCrossing → t.crossingKeys.length + 1 ≤ t.equalities + t.leaves)
  | .equality cs, h => by
      have := RForest.crossings_le_aux cs h.2.2
      simp only [RTree.crossingKeys, RTree.equalities, RTree.leaves]; omega
  | .crossing _ _ _ c, h => by
      have hc := RTree.crossings_le_aux c h.2
      have hn : c.NotCrossing := by
        rcases c with _ | _ | _ | _
        · trivial
        · exact absurd h.1 id
        · exact absurd h.1 id
        · trivial
      have := hc.2 hn
      refine ⟨?_, fun hf => absurd hf id⟩
      simp only [RTree.crossingKeys, RTree.equalities, RTree.leaves, List.length_cons]; omega
  | .readout _ _ _ _, _ => by simp [RTree.crossingKeys, RTree.equalities, RTree.leaves]
  | .corner _, _ => by simp [RTree.crossingKeys, RTree.equalities, RTree.leaves]

theorem RForest.crossings_le_aux : ∀ cs : RForest, cs.Normal →
    cs.crossingKeys.length ≤ cs.equalities + cs.leaves
  | .nil, _ => by simp [RForest.crossingKeys, RForest.equalities, RForest.leaves]
  | .cons t rest, h => by
      have h1 := (RTree.crossings_le_aux t h.1).1
      have h2 := RForest.crossings_le_aux rest h.2
      simp only [RForest.crossingKeys, RForest.equalities, RForest.leaves, List.length_append]; omega
end

/-- **A tree in normal form with `s` leaves has at most `s - 1` equality tensors.** -/
theorem RTree.Normal.equalities_le {t : RTree} (h : t.Normal) : t.equalities + 1 ≤ t.leaves :=
  RTree.equalities_add_one_le t h

/-- A tree in normal form has a leaf. -/
theorem RTree.Normal.leaves_pos {t : RTree} (h : t.Normal) : 0 < t.leaves := by
  have := h.equalities_le; omega

/-- **A tree in normal form with `s` leaves has at most `2s - 1` legs** between leaves and equality tensors, the leg
above the root included. -/
theorem RTree.Normal.legs_le {t : RTree} (h : t.Normal) : t.legs + 1 ≤ 2 * t.leaves := by
  have := h.equalities_le; unfold RTree.legs; omega

/-- **Each leg of a tree in normal form has at most one crossing**: there are at most as many crossings as legs. -/
theorem RTree.Normal.crossings_le_legs {t : RTree} (h : t.Normal) : t.crossings ≤ t.legs :=
  (RTree.crossings_le_aux t h).1

/-- A tree in normal form with `s` leaves has at most `2s - 1` crossings. -/
theorem RTree.Normal.crossings_le {t : RTree} (h : t.Normal) : t.crossings + 1 ≤ 2 * t.leaves :=
  le_trans (Nat.add_le_add_right h.crossings_le_legs 1) h.legs_le

/-- **A tree in normal form with `s` leaves has at most `4s - 2` nodes.** -/
theorem RTree.Normal.nodes_add_two_le {t : RTree} (h : t.Normal) : t.nodes + 2 ≤ 4 * t.leaves := by
  have h1 := h.equalities_le
  have h2 := h.crossings_le_legs
  rw [RTree.nodes_eq_add]; unfold RTree.legs at h2; omega

/-- **A tree in normal form with `s` leaves has fewer than `4s` nodes.** -/
theorem RTree.Normal.nodes_lt {t : RTree} (h : t.Normal) : t.nodes < 4 * t.leaves := by
  have := h.nodes_add_two_le; omega

/-! ## Counts of a record -/

namespace Record

variable (r : Record)

/-- All trees of a record: the trees of the vertices and the hanging trees of the stretches. -/
def trees : List RTree := r.vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd

/-- **The leaves of the trees** of a record. -/
def treeLeaves : ℕ := (r.trees.map RTree.leaves).sum

/-- The corner leaves of the trees. -/
def treeCorners : ℕ := (r.trees.map RTree.corners).sum

/-- The readout leaves of the trees. -/
def treeReadouts : ℕ := (r.trees.map RTree.readouts).sum

/-- The crossings of the trees. -/
def treeCrossings : ℕ := (r.trees.map RTree.crossings).sum

/-- The keys of the crossings of all trees. -/
def crossingKeys : List ℕ := r.trees.flatMap RTree.crossingKeys

/-- The keys of the readout leaves of all trees. -/
def readoutKeys : List ℕ := r.trees.flatMap RTree.readoutKeys

/-- All items of the readings, face after face. -/
def allItems : List RItem := r.faces.flatMap fun f => f.2.1.flatten

/-- **The items of the readings name the trees**: an item that is a side of a crossing has the key of a crossing of
the trees, an item that is a readout leaf has the key of a readout leaf of the trees, and no two items have the
same key and side. -/
def ItemsKeyed : Prop :=
  (r.allItems.map fun i => (i.key, i.side)).Nodup ∧
    ∀ i ∈ r.allItems, (i.side.isSome → i.key ∈ r.crossingKeys) ∧ (i.side = none → i.key ∈ r.readoutKeys)

theorem treeNodes_eq_sum : r.treeNodes = (r.trees.map RTree.nodes).sum := by
  simp [treeNodes, trees, List.sum_append, List.flatMap, List.sum_flatten, Function.comp_def]

theorem items_eq_length : r.items = r.allItems.length := by
  simp [items, allItems, List.length_flatMap]

/-- **A tree of a record in normal form** is in normal form or is the equality tensor with no further leg. -/
theorem TreesNormal.mem {r : Record} (h : r.TreesNormal) : ∀ t ∈ r.trees, t.VertexNormal := by
  intro t ht
  simp only [trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨s, hs, u, hu, rfl⟩
  · exact h.1 v hv
  · exact Or.inl (h.2 s hs u hu)

/-- **The hanging trees of a record in normal form** are in normal form. -/
theorem TreesNormal.mem_stretch {r : Record} (h : r.TreesNormal) :
    ∀ g ∈ r.stretches.flatMap (fun s => s.2), g.2.Normal := by
  intro g hg
  obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp hg
  exact h.2 s hs g hg'

/-- A tree in normal form is in the normal form of the tree of a vertex. -/
theorem RTree.VertexNormal.of_normal {t : RTree} (h : t.Normal) : t.VertexNormal := Or.inl h

/-- A tree in normal form has a leaf; the other trees have none. -/
theorem RTree.VertexNormal.leaves_pos_or_dead {t : RTree} (h : t.VertexNormal) :
    0 < t.leaves ∨ t = .equality .nil :=
  h.imp_left RTree.Normal.leaves_pos

/-- **A tree in normal form, or with no further leg,** has at most `4s + 1` nodes and at most `2s` crossings, `s` its
leaves. -/
theorem RTree.VertexNormal.counts {t : RTree} (h : t.VertexNormal) :
    t.nodes ≤ 4 * t.leaves + 1 ∧ t.crossings ≤ 2 * t.leaves := by
  rcases h with h | rfl
  · have := h.nodes_add_two_le; have := h.crossings_le; omega
  · simp [RTree.nodes, RForest.nodes, RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]

private theorem sum_le_of_le {l : List RTree} {f g : RTree → ℕ} (h : ∀ t ∈ l, f t ≤ g t) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (by simp)) (ih fun t ht => h t (by simp [ht]))

/-- **The nodes and crossings of the trees of a record in normal form**: at most `4λ` nodes, one more for each vertex,
and at most `2λ` crossings, `λ` the leaves. -/
theorem treeNodes_le {r : Record} (h : r.TreesNormal) :
    r.treeNodes ≤ 4 * r.treeLeaves + r.vertexTrees.length ∧ r.treeCrossings ≤ 2 * r.treeLeaves := by
  rw [treeNodes_eq_sum]
  unfold treeLeaves treeCrossings
  have kv : ∀ l : List (ℕ × RTree), (∀ v ∈ l, v.2.VertexNormal) →
      ((l.map Prod.snd).map RTree.nodes).sum ≤ 4 * ((l.map Prod.snd).map RTree.leaves).sum + l.length ∧
      ((l.map Prod.snd).map RTree.crossings).sum ≤ 2 * ((l.map Prod.snd).map RTree.leaves).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
        have h2 := ih fun t ht => hl t (by simp [ht])
        have h1 := RTree.VertexNormal.counts (hl a (by simp))
        simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have ks : ∀ l : List RTree, (∀ t ∈ l, t.Normal) →
      (l.map RTree.nodes).sum ≤ 4 * (l.map RTree.leaves).sum ∧
      (l.map RTree.crossings).sum ≤ 2 * (l.map RTree.leaves).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
        have h1 := (hl a (by simp)).nodes_add_two_le
        have h1' := (hl a (by simp)).crossings_le
        have h2 := ih fun t ht => hl t (by simp [ht])
        simp only [List.map_cons, List.sum_cons]; omega
  have h₁ := kv r.vertexTrees h.1
  have h₂ := ks (r.stretches.flatMap fun s => s.2.map Prod.snd) fun t ht => by
    simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨s, hs, u, hu, rfl⟩ := ht
    exact h.2 s hs u hu
  simp only [trees, List.map_append, List.sum_append]
  omega

theorem treeLeaves_eq' : r.treeLeaves = r.treeCorners + r.treeReadouts := by
  unfold treeLeaves treeCorners treeReadouts
  induction r.trees with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, RTree.leaves_eq_add, ih]; omega

/-- **All trees together have fewer than `8|G|` nodes** (proof of Lemma 14.23, `Trees and items`): corner leaves and
vertices are half the darts, at most `2|E|` darts, and four times the readout leaves with the darts at most `4|V| + 2|E|`; with `|V| > 0` the trees have at most `4|E| + 4|V| < 8(|V| + |E|)`
nodes. -/
theorem treeNodes_lt {r : Record} (h : r.TreesNormal) {v e : ℕ}
    (hc : 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count) (hce : r.graph.count ≤ 2 * e)
    (hr : 4 * r.treeReadouts + r.graph.count ≤ 4 * v + 2 * e) (hv : 0 < v) :
    r.treeNodes < 8 * (v + e) := by
  have h₁ := (treeNodes_le h).1
  have h₂ := r.treeLeaves_eq'
  omega

/-- **The leaves of the trees are at most `|E| + |V| + |E|/2 ≤ 2|G|`**, read off the corner identity and the bound on
the readout leaves. -/
theorem treeLeaves_le_of {r : Record} {v e : ℕ}
    (hc : 2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count) (hce : r.graph.count ≤ 2 * e)
    (hr : 4 * r.treeReadouts + r.graph.count ≤ 4 * v + 2 * e) : r.treeLeaves ≤ 2 * (v + e) := by
  have := r.treeLeaves_eq'
  omega

theorem treeLeaves_eq : r.treeLeaves = r.treeCorners + r.treeReadouts := by
  unfold treeLeaves treeCorners treeReadouts
  induction r.trees with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, RTree.leaves_eq_add, ih]; omega

/-- **The leaves of the trees are at most `|E| + |V| + |E|/2 ≤ 2|G|`**: at most `|E|` corner leaves, and at most
`|V|` readout leaves of the entrance and one for each of at most `|E|/2` moves. -/
theorem treeLeaves_le {r : Record} {v e m : ℕ} (hc : r.treeCorners ≤ e) (hr : r.treeReadouts ≤ v + m)
    (hm : m ≤ e / 2) : r.treeLeaves ≤ e + v + e / 2 ∧ r.treeLeaves ≤ 2 * (v + e) := by
  rw [treeLeaves_eq]; omega

theorem crossingKeys_length : r.crossingKeys.length = r.treeCrossings := by
  simp [crossingKeys, treeCrossings, List.length_flatMap]; rfl

theorem readoutKeys_length : r.readoutKeys.length = r.treeReadouts := by
  simp [readoutKeys, treeReadouts, List.length_flatMap]; rfl

/-- In normal form, the crossings of all trees are at most twice their leaves. -/
theorem treeCrossings_le {r : Record} (h : r.TreesNormal) : r.treeCrossings ≤ 2 * r.treeLeaves :=
  (treeNodes_le h).2

/-- **Items of keyed readings are at most two for each crossing and one for each readout leaf.** -/
theorem items_le (hk : r.ItemsKeyed) : r.items ≤ 2 * r.treeCrossings + r.treeReadouts := by
  classical
  rw [items_eq_length, ← crossingKeys_length, ← readoutKeys_length]
  set L := r.allItems
  have hsplit : L.length = (L.filter fun i => i.side.isSome).length + (L.filter fun i => !i.side.isSome).length := by
    have := List.length_eq_length_filter_add (l := L) (fun i => i.side.isSome)
    simpa using this
  -- the sides of crossings
  have h1 : (L.filter fun i => i.side.isSome).length ≤ 2 * r.crossingKeys.length := by
    have hnd : ((L.filter fun i => i.side.isSome).map fun i => (i.key, i.side)).Nodup :=
      (hk.1.sublist ((List.filter_sublist).map _))
    have hsub : ((L.filter fun i => i.side.isSome).map fun i => (i.key, i.side)).toFinset ⊆
        r.crossingKeys.toFinset ×ˢ ({some false, some true} : Finset (Option Bool)) := by
      intro p hp
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hp
      obtain ⟨i, ⟨hi, hs⟩, rfl⟩ := hp
      simp only [Finset.mem_product, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨(hk.2 i hi).1 hs, ?_⟩
      rcases i with ⟨_, _ | _ | _, _⟩ <;> simp_all
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_product, List.length_map] at this
    have h2 : ({some false, some true} : Finset (Option Bool)).card = 2 := by decide
    rw [h2] at this
    have := List.toFinset_card_le r.crossingKeys
    nlinarith
  -- the readout leaves
  have h2 : (L.filter fun i => !i.side.isSome).length ≤ r.readoutKeys.length := by
    have hnd : ((L.filter fun i => !i.side.isSome).map fun i => i.key).Nodup := by
      have h0 : ((L.filter fun i => !i.side.isSome).map fun i => (i.key, i.side)).Nodup :=
        (hk.1.sublist ((List.filter_sublist).map _))
      have heq : ((L.filter fun i => !i.side.isSome).map fun i => (i.key, i.side)) =
          ((L.filter fun i => !i.side.isSome).map fun i => i.key).map fun k => (k, (none : Option Bool)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro i hi
        simp only [List.mem_filter, Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hi
        simp [hi.2]
      rw [heq] at h0
      exact List.Nodup.of_map _ h0
    have hsub : ((L.filter fun i => !i.side.isSome).map fun i => i.key).toFinset ⊆ r.readoutKeys.toFinset := by
      intro k hk'
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hk' ⊢
      obtain ⟨i, ⟨hi, hs⟩, rfl⟩ := hk'
      refine (hk.2 i hi).2 ?_
      simpa using hs
    have := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
    exact this.trans (List.toFinset_card_le _)
  omega

/-- **The readings have at most `2·4g + 2g = 10g` items**, when the trees are in normal form with at most `2g`
leaves and the readings are keyed. -/
theorem items_le_ten {r : Record} (h : r.TreesNormal) (hk : r.ItemsKeyed) {g : ℕ} (hl : r.treeLeaves ≤ 2 * g) :
    r.items ≤ 10 * g := by
  have h1 := r.items_le hk
  have h2 := treeCrossings_le h
  have h3 := r.treeLeaves_eq
  omega

end Record

end SymPlGH.Paper.Section14Record
