module

public import SymPlGH.Paper.Section14RecordMoveWLPCounts
public import SymPlGH.Paper.Section14RecordMoveClearVertexShape
public import SymPlGH.Paper.Section14RecordMoveWLPMembers
public import SymPlGH.Paper.Section14RecordMoveWLPRunInvLists
public import SymPlGH.Paper.Section14RecordNormSpec
public import SymPlGH.Paper.Section14RecordMoveWBBareSpec
public import SymPlGH.Paper.Section14RecordMoveWBPieces

/-!
# The trees after the move at an unshaded doubled leaf (Lemma 14.11 on records, proof of Lemma 14.23)

The move at a doubled leaf at `d` (`wlpStep`) keeps the trees of the vertices other than the leaf and the hub, moves
the tree of the leaf and the stretches of its two edges into the stretch on the edge before `P_z`, and replaces the
tree of the hub by its further legs with the readout leaf of (B2) (`hubAfter`). So every tree after the move is the
new tree of the hub, a tree of the record, or the tree of the leaf (`wlpStep_trees_cases`); the new tree of the hub
is in normal form when the old one is (`hubAfter_normal`); the trees refer to the program (`wlpStep_treesBelow`) and
their readout leaves fit (`wlpStep_fit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- The readout leaf of (B2) after the move at `d`: the fresh key, the listed readout and the node of its string. -/
def Record.leafReadout (lk : LeafEmission) (r : Record) (d : ℕ) : Option (ℕ × ℕ × ℕ) :=
  (lk.readout r d).map fun x => (r.freshKey, x.1, x.2)

/-! ## The record after the move -/

/-- **The parts of the record after the move**: the cleared tree of the hub splits; the remaining graph, the trees
of the vertices and the stretches are those of the move; the program and the expressions are extended; the
exponent is kept; the bigon is dropped, the face beyond the leg of `P_z` gets new entries and a new content, and the
other faces keep their entries and contents, all with their darts renumbered. -/
theorem wlpStep_parts {K : RecordKit} {letters : List ℕ} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}
    (h : wlpStep ops lk r d = some r') :
    ∃ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) ∧
      r'.graph = r.graph.leafGraph d ∧
      r'.vertexTrees = r.leafVertexTrees d (hubAfter (r.leafReadout lk d) th) ∧
      r'.stretches = r.leafStretches d ∧
      (∃ more, r'.program = r.program ++ more) ∧ (∃ new, r'.exprs = r.exprs ++ new) ∧ r'.q = r.q ∧
      ∃ (E : (List ℕ × List (List RItem) × ℕ) → List (List RItem)) (c : ℕ),
        r'.faces = r.faces.filterMap (fun f => if d ∈ f.1 then none
          else if r.graph.leafKi d ∈ f.1 then some (f.1.map (r.graph.leafRank d), E f, c)
          else some (f.1.map (r.graph.leafRank d), f.2.1, f.2.2)) ∧
        ∀ f, (E f).length = f.2.1.length := by
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · simp only [hs, Option.some.injEq] at h
    subst h
    obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := wlpContent_ext ops lk r d U
      ((r.leafInterval d).flatMap (fun t => t.2.ritems) ++ readoutItems ((lk.readout r d).map fun x => (r.freshKey, x.1, x.2)))
    refine ⟨U, cz, th, rfl, rfl, rfl, rfl, ⟨lk.prog r d ++ mp, by rw [hmp]; simp⟩,
      ⟨lk.exprs r d ++ me, by rw [hme]; simp⟩, rfl, _, _, rfl, ?_⟩
    intro f; simp

/-! ## The tree of the hub -/

/-- The key of the crossing by `U`, if any. -/
def leafUKey : Option (ℕ × ℕ × Bool) → List ℕ
  | some (k, _, _) => [k]
  | none => []

/-- The near side of the crossing by `U`, read in the bigon. -/
def leafNear : Option (ℕ × ℕ × Bool) → List RItem
  | some (k, p, _) => [⟨k, some false, p⟩]
  | none => []

/-- The far side of the crossing by `U`, read in the face beyond. -/
def leafFar : Option (ℕ × ℕ × Bool) → List RItem
  | some (k, p, _) => [⟨k, some true, p⟩]
  | none => []

/-- **The cleared tree of the hub**: the leg of `P_z`, crossed by `U` or not, alone or as the first leg of an
equality tensor over the further legs. -/
theorem leafHub_cases {t : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (h : hubSplit t = some (U, cz, th)) :
    (∃ k p inv, U = some (k, p, inv) ∧ (t = .equality (.cons (.crossing k p inv (.corner cz)) th) ∨
      (t = .crossing k p inv (.corner cz) ∧ th = .nil))) ∨
    (U = none ∧ (t = .equality (.cons (.corner cz) th) ∨ (t = .corner cz ∧ th = .nil))) := by
  rcases t with cs | ⟨k, p, inv, c⟩ | ⟨key, kk, pp, dd⟩ | cz'
  · rcases cs with _ | ⟨X, th'⟩
    · simp [hubSplit] at h
    · rcases X with cs' | ⟨k, p, inv, c⟩ | ⟨key, kk, pp, dd⟩ | cz'
      · simp [hubSplit] at h
      · rcases c with cs'' | ⟨k', p', inv', c'⟩ | ⟨key, kk, pp, dd⟩ | cz'
        · simp [hubSplit] at h
        · simp [hubSplit] at h
        · simp [hubSplit] at h
        · simp only [hubSplit, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact Or.inl ⟨_, _, _, rfl, Or.inl rfl⟩
      · simp [hubSplit] at h
      · simp only [hubSplit, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inr ⟨rfl, Or.inl rfl⟩
  · rcases c with cs'' | ⟨k', p', inv', c'⟩ | ⟨key, kk, pp, dd⟩ | cz'
    · simp [hubSplit] at h
    · simp [hubSplit] at h
    · simp [hubSplit] at h
    · simp only [hubSplit, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inl ⟨_, _, _, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · simp [hubSplit] at h
  · simp only [hubSplit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- **The cleared tree of the hub against its further legs**: the key, leaf, corner leaf and items of the leg of
`P_z`, and nothing else. -/
theorem leafHub_rest {t : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (h : hubSplit t = some (U, cz, th)) :
    t.keys = leafUKey U ++ th.keys ∧ (∀ b, t.NodesBelow b → th.NodesBelow b) ∧
      (∀ ws, t.ReadoutsFit ws → RTree.ReadoutsFit ws (.equality th)) ∧
      t.leaves = 1 + th.leaves ∧ t.corners = 1 + th.corners ∧
      t.crossingKeys = leafUKey U ++ th.crossingKeys ∧ t.readoutKeys = th.readoutKeys ∧
      t.ritems = leafNear U ++ leafFar U ++ th.ritems ∧
      ∀ κ, κ ∉ leafUKey U → t.invOf κ = RForest.invOf κ th := by
  rcases leafHub_cases h with ⟨k, p, inv, rfl, (rfl | ⟨rfl, rfl⟩)⟩ | ⟨rfl, (rfl | ⟨rfl, rfl⟩)⟩
  · refine ⟨by simp [RTree.keys, RForest.keys, leafUKey], fun b hb => hb.2, fun ws hw => hw.2,
      by simp [RTree.leaves, RForest.leaves], by simp [RTree.corners, RForest.corners],
      by simp [RTree.crossingKeys, RForest.crossingKeys, leafUKey], by simp [RTree.readoutKeys, RForest.readoutKeys],
      by simp [RTree.ritems, RForest.ritems, leafNear, leafFar], fun κ hκ => ?_⟩
    have : k ≠ κ := fun e => hκ (by simp [leafUKey, e])
    simp [RTree.invOf, RForest.invOf, this]
  · refine ⟨by simp [RTree.keys, RForest.keys, leafUKey], fun b _ => trivial, fun ws _ => trivial,
      by simp [RTree.leaves, RForest.leaves], by simp [RTree.corners, RForest.corners],
      by simp [RTree.crossingKeys, RForest.crossingKeys, leafUKey], by simp [RTree.readoutKeys, RForest.readoutKeys],
      by simp [RTree.ritems, RForest.ritems, leafNear, leafFar], fun κ hκ => ?_⟩
    have : k ≠ κ := fun e => hκ (by simp [leafUKey, e])
    simp [RTree.invOf, RForest.invOf, this]
  · exact ⟨by simp [RTree.keys, RForest.keys, leafUKey], fun b hb => hb.2, fun ws hw => hw.2,
      by simp [RTree.leaves, RForest.leaves], by simp [RTree.corners, RForest.corners],
      by simp [RTree.crossingKeys, RForest.crossingKeys, leafUKey], by simp [RTree.readoutKeys, RForest.readoutKeys],
      by simp [RTree.ritems, RForest.ritems, leafNear, leafFar], fun κ _ => by simp [RTree.invOf, RForest.invOf]⟩
  · exact ⟨by simp [RTree.keys, RForest.keys, leafUKey], fun b _ => trivial, fun ws _ => trivial,
      by simp [RTree.leaves, RForest.leaves], by simp [RTree.corners, RForest.corners],
      by simp [RTree.crossingKeys, RForest.crossingKeys, leafUKey], by simp [RTree.readoutKeys, RForest.readoutKeys],
      by simp [RTree.ritems, RForest.ritems, leafNear, leafFar], fun κ _ => by simp [RTree.invOf, RForest.invOf]⟩

theorem hubAfter_cases (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) :
    (∃ key k p, ro = some (key, k, p) ∧ th = .nil ∧ hubAfter ro th = .readout key k p 0) ∨
    (∃ key k p, ro = some (key, k, p) ∧ hubAfter ro th = .equality (.cons (.readout key k p 0) th)) ∨
      (ro = none ∧ ∃ t, th = .cons t .nil ∧ hubAfter ro th = t) ∨ (ro = none ∧ hubAfter ro th = .equality th) := by
  rcases ro with _ | ⟨key, k, p⟩
  · cases th with
    | nil => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | cons t rest =>
      cases rest with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl, t, rfl, rfl⟩))
      | cons u rest' => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · cases th with
    | nil => exact Or.inl ⟨key, k, p, rfl, rfl, rfl⟩
    | cons t rest => exact Or.inr (Or.inl ⟨key, k, p, rfl, rfl⟩)

theorem RForest.length_pos_of_cons_normal {X : RTree} {th : RForest} (h : (RTree.equality (.cons X th)).Normal) :
    1 ≤ th.length := by
  have := h.1; simp only [RForest.length] at this; omega

/-- **The tree of the hub after the move is in normal form.** -/
theorem hubAfter_normal (ro : Option (ℕ × ℕ × ℕ)) {X : RTree} {th : RForest}
    (h : (RTree.equality (.cons X th)).Normal) : (hubAfter ro th).Normal := by
  have hl := RForest.length_pos_of_cons_normal h
  have hne : th.NoEquality := h.2.1.2
  have hn : th.Normal := h.2.2.2
  rcases hubAfter_cases ro th with ⟨key, k, p, -, rfl, e⟩ | ⟨key, k, p, -, e⟩ | ⟨-, t, rfl, e⟩ | ⟨rfl, e⟩
  · simp [RForest.length] at hl
  · rw [e]; exact ⟨by simp only [RForest.length]; omega, ⟨trivial, hne⟩, ⟨trivial, hn⟩⟩
  · rw [e]; exact hn.1
  · rw [e]
    refine ⟨?_, hne, hn⟩
    cases th with
    | nil => simp [RForest.length] at hl
    | cons t rest =>
      cases rest with
      | nil =>
        change t = _ at e
        have h1 := hne.1
        rw [e] at h1
        exact (h1 : False).elim
      | cons u rest' => simp only [RForest.length]; omega

/-- The tree of the hub after the move refers to the program below `b` when its further legs and its readout do. -/
theorem hubAfter_nodesBelow (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) (b : ℕ) (hth : th.NodesBelow b)
    (hro : ∀ x, ro = some x → x.2.2 < b) : (hubAfter ro th).NodesBelow b := by
  rcases hubAfter_cases ro th with ⟨key, k, p, hr, rfl, e⟩ | ⟨key, k, p, hr, e⟩ | ⟨-, t, rfl, e⟩ | ⟨-, e⟩
  · rw [e]; exact hro _ hr
  · rw [e]; exact ⟨hro _ hr, hth⟩
  · rw [e]; exact hth.1
  · rw [e]; exact hth

/-- The readout leaves of the tree of the hub after the move fit. -/
theorem hubAfter_fit (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) (ws : WordProgram)
    (hth : RTree.ReadoutsFit ws (.equality th)) : (hubAfter ro th).ReadoutsFit ws := by
  rcases hubAfter_cases ro th with ⟨key, k, p, -, rfl, e⟩ | ⟨key, k, p, -, e⟩ | ⟨-, t, rfl, e⟩ | ⟨-, e⟩
  · rw [e]; simp [RTree.ReadoutsFit, peel, Fits]
  · rw [e]; exact ⟨trivial, hth⟩
  · rw [e]; exact hth.1
  · rw [e]; exact hth

/-- The keys of the tree of the hub after the move: those of the readout leaf and of the further legs. -/
theorem hubAfter_keys (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) :
    (hubAfter ro th).keys = (match ro with | some (key, _, _) => [key] | none => []) ++ th.keys := by
  rcases hubAfter_cases ro th with ⟨key, k, p, rfl, rfl, e⟩ | ⟨key, k, p, rfl, e⟩ | ⟨rfl, t, rfl, e⟩ | ⟨rfl, e⟩
  · rw [e]; simp [RTree.keys, RForest.keys]
  · rw [e]; simp [RTree.keys, RForest.keys]
  · rw [e]; simp [RForest.keys]
  · rw [e]; simp [RTree.keys]

/-! ## The trees after the move -/

theorem Record.vertexTreeAt_cases (r : Record) (j : ℕ) :
    (j, r.vertexTreeAt j) ∈ r.vertexTrees ∨ r.vertexTreeAt j = .equality .nil := by
  unfold Record.vertexTreeAt
  cases hl : r.vertexTrees.lookup j with
  | none => exact Or.inr rfl
  | some t => exact Or.inl (mem_of_lookup_eq_some hl)

theorem Record.mem_stretchAt (r : Record) {i : ℕ} {t : Bool × RTree} (h : t ∈ r.stretchAt i) :
    (i, r.stretchAt i) ∈ r.stretches := by
  unfold Record.stretchAt at h ⊢
  cases hl : r.stretches.lookup i with
  | none => simp [hl] at h
  | some l => exact mem_of_lookup_eq_some hl

theorem Record.mem_trees_of_vertex (r : Record) {v : ℕ × RTree} (h : v ∈ r.vertexTrees) : v.2 ∈ r.trees :=
  List.mem_append_left _ (List.mem_map_of_mem h)

theorem Record.mem_trees_of_stretch (r : Record) {i : ℕ} {t : Bool × RTree} (h : t ∈ r.stretchAt i) :
    t.2 ∈ r.trees :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, r.mem_stretchAt h, List.mem_map_of_mem (by
    unfold Record.stretchAt at h ⊢; exact h)⟩)

variable {lk : LeafEmission} {r r' : Record} {d : ℕ} {K : RecordKit} {letters : List ℕ}
  {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt letters bank Gen}

/-- The trees of a record are those of its vertices and of its stretches. -/
theorem Record.trees_eq (r : Record) :
    r.trees = r.vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd := rfl

/-- **Every tree after the move** is the new tree of the hub, a tree of the record, or the tree of the leaf. -/
theorem wlpStep_trees_cases (h : wlpStep ops lk r d = some r') {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    ∀ t ∈ r'.trees, t = hubAfter (r.leafReadout lk d) th ∨ t ∈ r.trees ∨ t = r.vertexTreeAt d := by
  obtain ⟨U', cz', th', hs', -, hv, hst, -⟩ := wlpStep_parts h
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨-, -, rfl⟩ := hs'
  intro t ht
  rw [Record.trees_eq, hv, hst, List.mem_append] at ht
  rcases ht with ht | ht
  · simp only [Record.leafVertexTrees, List.map_cons, List.mem_cons, List.map_map, List.mem_map,
      Function.comp_def] at ht
    rcases ht with rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (r.mem_trees_of_vertex (List.mem_of_mem_filter hv)))
  · simp only [Record.leafStretches, List.flatMap_map, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨i, -, u, hu, rfl⟩ := ht
    split at hu
    · rcases List.mem_append.mp hu with hu | hu
      · exact Or.inr (Or.inl (r.mem_trees_of_stretch hu))
      · simp only [Record.leafInterval, List.mem_append, List.mem_cons] at hu
        rcases hu with hu | rfl | hu
        · exact Or.inr (Or.inl (r.mem_trees_of_stretch hu))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl (r.mem_trees_of_stretch hu))
    · exact Or.inr (Or.inl (r.mem_trees_of_stretch hu))

/-- The tree of the hub is a tree of the record. -/
theorem hub_mem_trees {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    (r.graph.leafR₂ d, r.vertexTreeAt (r.graph.leafR₂ d)) ∈ r.vertexTrees := by
  rcases r.vertexTreeAt_cases (r.graph.leafR₂ d) with h | h
  · exact h
  · rw [h] at hs; simp [hubSplit] at hs


/-- **The trees after the move refer to the program**, when the node of the readout of (B2) does. -/
theorem wlpStep_treesBelow (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r')
    (hro : ∀ x, lk.readout r d = some x → x.2 < r'.program.length) :
    ∀ t ∈ r'.trees, t.NodesBelow r'.program.length := by
  obtain ⟨U, cz, th, hs, -, -, -, ⟨more, hm⟩, -⟩ := wlpStep_parts h
  have hle : r.program.length ≤ r'.program.length := by rw [hm, List.length_append]; omega
  have hhub := (leafHub_rest hs).2.1 _ (hI.treesBelow _ (r.mem_trees_of_vertex (hub_mem_trees hs)))
  intro t ht
  rcases wlpStep_trees_cases h hs t ht with rfl | ht | rfl
  · refine hubAfter_nodesBelow _ th _ (RForest.nodesBelow_mono hle th hhub) ?_
    intro x hx
    simp only [Record.leafReadout, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hro y hy
  · exact RTree.nodesBelow_mono hle t (hI.treesBelow t ht)
  · rcases r.vertexTreeAt_cases d with hl | hl
    · exact RTree.nodesBelow_mono hle _ (hI.treesBelow _ (r.mem_trees_of_vertex hl))
    · rw [hl]; trivial

/-- **The readout leaves of the trees after the move fit their strings.** -/
theorem wlpStep_fit (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') :
    ∀ t ∈ r'.trees, t.ReadoutsFit r'.program := by
  obtain ⟨U, cz, th, hs, -, -, -, ⟨more, hm⟩, -⟩ := wlpStep_parts h
  have hmem := r.mem_trees_of_vertex (hub_mem_trees hs)
  have hhub := (leafHub_rest hs).2.2.1 _
    (RTree.readoutsFit_of_append _ more hI.backward _ (hI.treesBelow _ hmem) (hI.fit _ hmem))
  intro t ht
  rw [hm]
  rcases wlpStep_trees_cases h hs t ht with rfl | ht | rfl
  · exact hubAfter_fit _ th _ hhub
  · exact RTree.readoutsFit_of_append _ _ hI.backward _ (hI.treesBelow t ht) (hI.fit t ht)
  · rcases r.vertexTreeAt_cases d with hl | hl
    · have := r.mem_trees_of_vertex hl
      exact RTree.readoutsFit_of_append _ _ hI.backward _ (hI.treesBelow _ this) (hI.fit _ this)
    · rw [hl]; trivial

end SymPlGH.Paper.Section14Record
