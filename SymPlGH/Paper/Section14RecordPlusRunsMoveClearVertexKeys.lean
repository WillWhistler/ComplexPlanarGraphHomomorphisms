module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexPairs
public import SymPlGH.Paper.Section14RecordPlusRunsWhole
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvItems
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvTrees
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvClear

/-!
# The crossings and readout leaves of the cleared record (Theorem 14.10, Lemma 14.23, Lemma 14.39)

The crossings of a tree are its near items, and its far items (`RTree.near_mem_ritems_iff`,
`RTree.far_mem_ritems_iff`); its readout leaves are its items without a side (`RTree.readout_mem_ritems`). The trees
of the cleared record are the other trees, and the chains of the cleared tree (`Record.clearVertex_rtrees`), so its
crossings and readout leaves are those of the other trees and the items of the chains
(`clearVertex_crossing_iff`, `clearVertex_readout_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **The crossings of a tree are its near items.** -/
theorem RTree.near_mem_ritems_iff : ∀ (t : RTree) (κ P : ℕ),
    (⟨κ, some false, P⟩ : RItem) ∈ t.ritems ↔ (κ, P) ∈ t.crossingsKN
  | .equality cs, κ, P => RForest.near_mem_ritems_iff cs κ P
  | .crossing key p _ c, κ, P => by
    have ih := RTree.near_mem_ritems_iff c κ P
    simp only [RTree.ritems, RTree.crossingsKN, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      RItem.mk.injEq, Prod.mk.injEq, ih, Option.some.injEq, Bool.false_eq_true, and_false, false_and, true_and]
    all_goals tauto
  | .readout _ _ _ _, κ, P => by simp [RTree.ritems, RTree.crossingsKN]
  | .corner _, κ, P => by simp [RTree.ritems, RTree.crossingsKN]

theorem RForest.near_mem_ritems_iff : ∀ (cs : RForest) (κ P : ℕ),
    (⟨κ, some false, P⟩ : RItem) ∈ cs.ritems ↔ (κ, P) ∈ cs.crossingsKN
  | .nil, _, _ => by simp [RForest.ritems, RForest.crossingsKN]
  | .cons t rest, κ, P => by
    simp only [RForest.ritems, RForest.crossingsKN, List.mem_append, RTree.near_mem_ritems_iff t κ P,
      RForest.near_mem_ritems_iff rest κ P]
end

mutual
/-- **The crossings of a tree are its far items.** -/
theorem RTree.far_mem_ritems_iff : ∀ (t : RTree) (κ P : ℕ),
    (⟨κ, some true, P⟩ : RItem) ∈ t.ritems ↔ (κ, P) ∈ t.crossingsKN
  | .equality cs, κ, P => RForest.far_mem_ritems_iff cs κ P
  | .crossing key p _ c, κ, P => by
    have ih := RTree.far_mem_ritems_iff c κ P
    simp only [RTree.ritems, RTree.crossingsKN, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      RItem.mk.injEq, Prod.mk.injEq, ih, Option.some.injEq, Bool.true_eq_false, and_false, false_and, true_and]
    all_goals tauto
  | .readout _ _ _ _, κ, P => by simp [RTree.ritems, RTree.crossingsKN]
  | .corner _, κ, P => by simp [RTree.ritems, RTree.crossingsKN]

theorem RForest.far_mem_ritems_iff : ∀ (cs : RForest) (κ P : ℕ),
    (⟨κ, some true, P⟩ : RItem) ∈ cs.ritems ↔ (κ, P) ∈ cs.crossingsKN
  | .nil, _, _ => by simp [RForest.ritems, RForest.crossingsKN]
  | .cons t rest, κ, P => by
    simp only [RForest.ritems, RForest.crossingsKN, List.mem_append, RTree.far_mem_ritems_iff t κ P,
      RForest.far_mem_ritems_iff rest κ P]
end

mutual
/-- **The readout leaves of a tree are its items without a side.** -/
theorem RTree.readout_mem_ritems : ∀ (t : RTree) (κ z : ℕ),
    (⟨κ, none, z⟩ : RItem) ∈ t.ritems ↔ ∃ d, (κ, z, d) ∈ t.readoutsKND
  | .equality cs, κ, z => RForest.readout_mem_ritems cs κ z
  | .crossing key p _ c, κ, z => by
    have ih := RTree.readout_mem_ritems c κ z
    simp only [RTree.ritems, RTree.readoutsKND, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      RItem.mk.injEq, ih, reduceCtorEq, and_false, false_and, false_or]
  | .readout key _ p d, κ, z => by
    simp only [RTree.ritems, RTree.readoutsKND, List.mem_singleton, RItem.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, -, rfl⟩; exact ⟨d, rfl, rfl, rfl⟩
    · rintro ⟨d', rfl, rfl, -⟩; exact ⟨rfl, trivial, rfl⟩
  | .corner _, κ, z => by simp [RTree.ritems, RTree.readoutsKND]

theorem RForest.readout_mem_ritems : ∀ (cs : RForest) (κ z : ℕ),
    (⟨κ, none, z⟩ : RItem) ∈ cs.ritems ↔ ∃ d, (κ, z, d) ∈ cs.readoutsKND
  | .nil, _, _ => by simp [RForest.ritems, RForest.readoutsKND]
  | .cons t rest, κ, z => by
    simp only [RForest.ritems, RForest.readoutsKND, List.mem_append, RTree.readout_mem_ritems t κ z,
      RForest.readout_mem_ritems rest κ z]
    constructor
    · rintro (⟨d, h⟩ | ⟨d, h⟩)
      · exact ⟨d, .inl h⟩
      · exact ⟨d, .inr h⟩
    · rintro ⟨d, h | h⟩
      · exact .inl ⟨d, h⟩
      · exact .inr ⟨d, h⟩
end

/-! ## The trees of the cleared record -/

theorem Record.clearVertex_rtrees {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
    {ws : WordProgram} (hd : r.clearData x = some (ρ, ch, gp, ws)) :
    (r.clearVertex x).rtrees = (r.clearBase x ch gp ws).rtrees := by
  unfold Record.clearVertex
  rw [hd]
  rfl

theorem Record.clearVertex_program {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
    {ws : WordProgram} (hd : r.clearData x = some (ρ, ch, gp, ws)) : (r.clearVertex x).program = ws := by
  unfold Record.clearVertex
  rw [hd]

theorem RTree.collapse_crossings_mem (L : List RTree) (κ P : ℕ) :
    (κ, P) ∈ (RTree.collapse L).crossingsKN ↔ ∃ c ∈ L, (κ, P) ∈ c.crossingsKN := by
  rw [← RTree.near_mem_ritems_iff, RTree.ritems_collapse, List.mem_flatMap]
  simp only [RTree.near_mem_ritems_iff]

theorem RTree.collapse_readouts_mem (L : List RTree) (κ z : ℕ) :
    (∃ d, (κ, z, d) ∈ (RTree.collapse L).readoutsKND) ↔ ∃ c ∈ L, ∃ d, (κ, z, d) ∈ c.readoutsKND := by
  rw [← RTree.readout_mem_ritems, RTree.ritems_collapse, List.mem_flatMap]
  simp only [RTree.readout_mem_ritems]

theorem takeWhile_dropWhile_mem {α : Type} (p : α → Bool) (L : List α) (c : α) :
    c ∈ L ↔ c ∈ L.dropWhile p ∨ c ∈ L.takeWhile p := by
  conv_lhs => rw [← List.takeWhile_append_dropWhile (p := p) (l := L)]
  rw [List.mem_append, or_comm]

/-- **The crossings of the cleared record**: those of the other trees, and those of the chains. -/
theorem clearVertex_crossing_iff {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
    {ws : WordProgram} (hd : r.clearData x = some (ρ, ch, gp, ws)) (hi : r.hubIndex x < r.vertexTrees.length)
    (κ P : ℕ) :
    (κ, P) ∈ Record.crossingItems (r.clearVertex x) ↔
      (∃ t ∈ r.otherTrees x, (κ, P) ∈ t.crossingsKN) ∨ (⟨κ, some false, P⟩ : RItem) ∈ ch.flatMap RTree.ritems := by
  unfold Record.crossingItems
  change _ ∈ List.flatMap _ (r.clearVertex x).rtrees ↔ _
  rw [Record.clearVertex_rtrees hd]
  have hp := (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hi).flatMap_right RTree.crossingsKN
  rw [hp.mem_iff, List.flatMap_append, List.mem_append, List.flatMap_cons, List.mem_append, List.mem_flatMap,
    List.mem_flatMap, RTree.collapse_crossings_mem, List.mem_flatMap]
  simp only [RTree.near_mem_ritems_iff]
  constructor
  · rintro (h | (⟨c, hc, h⟩ | ⟨c, hc, h⟩))
    · exact .inl h
    · exact .inr ⟨c, (List.dropWhile_sublist _).subset hc, h⟩
    · exact .inr ⟨c, (List.takeWhile_sublist _).subset hc, h⟩
  · rintro (h | ⟨c, hc, h⟩)
    · exact .inl h
    · rcases (takeWhile_dropWhile_mem (fun t => t.cornerNames.isEmpty) ch c).mp hc with hc | hc
      · exact .inr (.inl ⟨c, hc, h⟩)
      · exact .inr (.inr ⟨c, hc, h⟩)

/-- **The readout leaves of the cleared record**: those of the other trees, and those of the chains. -/
theorem clearVertex_readout_iff {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
    {ws : WordProgram} (hd : r.clearData x = some (ρ, ch, gp, ws)) (hi : r.hubIndex x < r.vertexTrees.length)
    (κ z : ℕ) :
    (∃ d, (κ, z, d) ∈ Record.readoutItems (r.clearVertex x)) ↔
      (∃ t ∈ r.otherTrees x, ∃ d, (κ, z, d) ∈ t.readoutsKND) ∨ (⟨κ, none, z⟩ : RItem) ∈ ch.flatMap RTree.ritems := by
  unfold Record.readoutItems
  change (∃ d, _ ∈ List.flatMap _ (r.clearVertex x).rtrees) ↔ _
  rw [Record.clearVertex_rtrees hd]
  have hp := (clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hi).flatMap_right RTree.readoutsKND
  simp only [hp.mem_iff, List.flatMap_append, List.mem_append, List.flatMap_cons, List.mem_flatMap]
  simp only [RTree.readout_mem_ritems]
  constructor
  · rintro ⟨d, h | (h | ⟨c, hc, h⟩)⟩
    · obtain ⟨t, ht, h⟩ := h; exact .inl ⟨t, ht, d, h⟩
    · obtain ⟨c, hc, d', h'⟩ := (RTree.collapse_readouts_mem _ κ z).mp ⟨d, h⟩
      exact .inr ⟨c, (List.dropWhile_sublist _).subset hc, d', h'⟩
    · exact .inr ⟨c, (List.takeWhile_sublist _).subset hc, d, h⟩
  · rintro (⟨t, ht, d, h⟩ | ⟨c, hc, d, h⟩)
    · exact ⟨d, .inl ⟨t, ht, h⟩⟩
    · rcases (takeWhile_dropWhile_mem (fun t => t.cornerNames.isEmpty) ch c).mp hc with hc | hc
      · obtain ⟨d', h'⟩ := (RTree.collapse_readouts_mem _ κ z).mpr ⟨c, hc, d, h⟩
        exact ⟨d', .inr (.inl h')⟩
      · exact ⟨d, .inr (.inr ⟨c, hc, h⟩)⟩

end SymPlGH.Paper.Section14Record
