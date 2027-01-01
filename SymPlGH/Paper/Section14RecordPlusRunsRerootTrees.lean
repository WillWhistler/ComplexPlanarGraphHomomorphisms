module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Relab

/-!
# Re-rooting on the items, from the crossings of the trees (Lemma 14.39(d))

A record `r'` with the program, the expressions, the forms and the contents of `r`, its items relabelled by
`relabel B N`, is a renaming of the letters of the items of `r` (`Record.RerootItems B N r r'`) as soon as its
crossings are those of `r` flipped at the keys `S` (`crossFlip B S`), its readout leaves are those of `r`, the keys
`B + κ` of `N` are those of the keys `κ` of `S`, the keys of `S` are keys of crossings, and the keys of `r` are
distinct and lie below `B` (`Record.rerootItems_of_trees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **A re-rooting on the items, from the crossings and readout leaves of the trees.** -/
theorem Record.rerootItems_of_trees {B : ℕ} {N S : List ℕ} {r r' : Record}
    (hprog : r'.program = r.program) (hexprs : r'.exprs = r.exprs) (hforms : r'.forms = r.forms)
    (hfaces : r'.faces = r.faces.map fun f => (f.1, f.2.1.map (List.map (relabel B N)), f.2.2))
    (hSN : ∀ κ, B + κ ∈ N ↔ κ ∈ S) (hS : ∀ κ ∈ S, κ ∈ (r.trees.flatMap RTree.crossData).map Prod.fst)
    (hkeys : (r.trees.flatMap RTree.keys).Nodup) (hB : ∀ t ∈ r.trees, ∀ κ ∈ t.keys, κ < B)
    (hitems : ∀ it ∈ r.allItems, it.key < B)
    (hcross : (r'.trees.flatMap RTree.crossData).Perm ((r.trees.flatMap RTree.crossData).map (crossFlip B S)))
    (hread : (r'.trees.flatMap RTree.readoutsKND).Perm (r.trees.flatMap RTree.readoutsKND)) :
    Record.RerootItems B N r r' := by
  have hflip : ∀ c : ℕ × ℕ × Bool, crossFlip B S c =
      (rerootKey B N c.1, c.2.1, if B + c.1 ∈ N then !c.2.2 else c.2.2) := crossFlip_eq B S N hSN
  have allKeys : ((r.trees.flatMap RTree.crossData).map Prod.fst ++
      (r.trees.flatMap RTree.readoutsKND).map Prod.fst).Nodup := (flatMap_keys_perm r.trees).nodup_iff.mp hkeys
  have crossKeys : ∀ c ∈ r.trees.flatMap RTree.crossData, c.1 < B := by
    intro c hc
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
    exact hB t ht _ (RTree.key_mem_of_crossData t c hc)
  have readKeys : ∀ c ∈ r.trees.flatMap RTree.readoutsKND, c.1 < B := by
    intro c hc
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
    exact hB t ht _ (RTree.key_mem_of_readouts t c hc)
  have read_off : ∀ c ∈ r.trees.flatMap RTree.readoutsKND, B + c.1 ∉ N := by
    intro c hc h
    rw [hSN] at h
    exact (List.nodup_append.mp allKeys).2.2 _ (hS _ h) _ (List.mem_map_of_mem hc) rfl
  refine ⟨hprog, hexprs, hforms, hfaces, hitems, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    unfold Record.crossingItems at hx
    rw [flatMap_crossingsKN] at hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact crossKeys c hc
  · intro x hx
    exact readKeys x hx
  · intro x
    unfold Record.crossingItems
    rw [flatMap_crossingsKN, flatMap_crossingsKN, (hcross.map _).mem_iff]
    simp only [List.map_map, List.mem_map, Function.comp, hflip]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨(c.1, c.2.1), ⟨c, hc, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, rfl⟩
  · intro x
    unfold Record.readoutItems
    rw [hread.mem_iff]
    constructor
    · intro hx; refine ⟨x, hx, ?_⟩; unfold rerootKey; rw [if_neg (read_off x hx)]
    · rintro ⟨y, hy, rfl⟩; unfold rerootKey; rw [if_neg (read_off y hy)]; exact hy
  · intro κ hκ
    unfold Record.crossingInvs
    rw [flatMap_crossingsKI, flatMap_crossingsKI]
    have hnd : ((r.trees.flatMap RTree.crossData).map Prod.fst).Nodup := (List.nodup_append.mp allKeys).1
    have hLn : (r.trees.flatMap RTree.crossData).Nodup := hnd.of_map Prod.fst
    have hinj : ∀ a ∈ r.trees.flatMap RTree.crossData, ∀ b ∈ r.trees.flatMap RTree.crossData, a.1 = b.1 → a = b :=
      fun a ha b hb e => List.inj_on_of_nodup_map hnd ha hb e
    have hnd₁ : (((r'.trees.flatMap RTree.crossData).map fun c => (c.1, c.2.2)).map Prod.fst).Nodup := by
      rw [List.map_map, (hcross.map _).nodup_iff, List.map_map]
      refine List.Nodup.map_on (fun a ha b hb e => hinj a ha b hb ?_) hLn
      simp only [Function.comp, hflip] at e
      exact rerootKey_inj (crossKeys a ha) (crossKeys b hb) e
    have hmem₁ : ∀ x, x ∈ (r'.trees.flatMap RTree.crossData).map (fun c => (c.1, c.2.2)) ↔
        ∃ c ∈ r.trees.flatMap RTree.crossData, x = (rerootKey B N c.1,
          if B + c.1 ∈ N then !c.2.2 else c.2.2) := by
      intro x
      rw [(hcross.map _).mem_iff]
      simp only [List.map_map, List.mem_map, Function.comp, hflip]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
    by_cases hex : ∃ c ∈ r.trees.flatMap RTree.crossData, c.1 = κ
    · obtain ⟨c, hc, rfl⟩ := hex
      have e0 := lookup_some_of (l := (r.trees.flatMap RTree.crossData).map fun c => (c.1, c.2.2)) (k := c.1)
        (b := c.2.2) (by rw [List.map_map]; exact hnd) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      rw [e0, Option.map_some]
      exact lookup_some_of hnd₁ ((hmem₁ _).mpr ⟨c, hc, rfl⟩)
    · rw [lookup_none_of (l := (r.trees.flatMap RTree.crossData).map fun c => (c.1, c.2.2)) (fun v hv => by
          obtain ⟨c, hc, e⟩ := List.mem_map.mp hv
          exact hex ⟨c, hc, congrArg Prod.fst e⟩), Option.map_none]
      refine lookup_none_of fun w hw => ?_
      obtain ⟨c, hc, e⟩ := (hmem₁ _).mp hw
      exact hex ⟨c, hc, rerootKey_inj (crossKeys c hc) hκ (congrArg Prod.fst e).symm⟩

end SymPlGH.Paper.Section14Record
