module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexReach

/-!
# The shared leaves of the cleared record (Theorem 14.10, Lemma 14.23)

An old leaf is shared after the clearing exactly when it was before (`clearVertex_shared`): the nodes of the items
are the nodes of the items of the trees (`itemNodes_iff`); the node of an item of the chains reaches an old leaf only
through an old item of the tree of the vertex, and reaches every old item of its atoms (`hubTok_reach`); the placed
cups are on the nodes of the gaps, which reach the old leaves only through old items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-- **The nodes of the items of a record are the nodes of the items of its trees.** -/
theorem itemNodes_iff {r : Record} (hI : ∀ it ∈ r.allItems, it ∈ r.rtrees.flatMap RTree.ritems) (p : ℕ) :
    p ∈ Record.itemNodes r ↔ ∃ it ∈ r.rtrees.flatMap RTree.ritems, it.node = p := by
  unfold Record.itemNodes
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro ((⟨it, hit, rfl⟩ | ⟨⟨κ, p'⟩, hc, rfl⟩) | ⟨⟨κ, p', d⟩, he, rfl⟩)
    · exact ⟨it, hI it hit, rfl⟩
    · unfold Record.crossingItems at hc
      obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp hc
      exact ⟨⟨κ, some false, p'⟩, List.mem_flatMap.mpr ⟨T, hT, (RTree.near_mem_ritems_iff T κ p').mpr hTc⟩, rfl⟩
    · unfold Record.readoutItems at he
      obtain ⟨T, hT, hTc⟩ := List.mem_flatMap.mp he
      exact ⟨⟨κ, none, p'⟩, List.mem_flatMap.mpr ⟨T, hT, (RTree.readout_mem_ritems T κ p').mpr ⟨d, hTc⟩⟩, rfl⟩
  · rintro ⟨⟨κ, s, p'⟩, hit, rfl⟩
    obtain ⟨T, hT, hiT⟩ := List.mem_flatMap.mp hit
    rcases s with _ | _ | _
    · obtain ⟨d, hd⟩ := (RTree.readout_mem_ritems T κ p').mp hiT
      exact .inr ⟨(κ, p', d), List.mem_flatMap.mpr ⟨T, hT, hd⟩, rfl⟩
    · exact .inl (.inr ⟨(κ, p'), List.mem_flatMap.mpr ⟨T, hT, (RTree.near_mem_ritems_iff T κ p').mp hiT⟩, rfl⟩)
    · exact .inl (.inr ⟨(κ, p'), List.mem_flatMap.mpr ⟨T, hT, (RTree.far_mem_ritems_iff T κ p').mp hiT⟩, rfl⟩)

section Hub

variable {K : RecordKit} {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)}
  {ws : WordProgram} (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

/-- The items of the trees of the cleared record: those of the other trees and of the chains. -/
theorem clearVertex_ritems {it : RItem} :
    it ∈ (r.clearVertex x).rtrees.flatMap RTree.ritems ↔
      it ∈ (r.otherTrees x).flatMap RTree.ritems ∨ it ∈ ch.flatMap RTree.ritems := by
  rw [Record.clearVertex_rtrees hd]
  have hp := ((clearBase_rtrees_perm (ch := ch) (gp := gp) (ws := ws) hs.hub_lt).flatMap_right RTree.ritems)
  rw [hp.mem_iff, List.flatMap_append, List.flatMap_cons, RTree.ritems_collapse, List.mem_append, List.mem_append]
  constructor
  · rintro (h | h | h)
    · exact .inl h
    · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      exact .inr (List.mem_flatMap.mpr ⟨c, (List.dropWhile_sublist _).subset hc, h⟩)
    · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      exact .inr (List.mem_flatMap.mpr ⟨c, (List.takeWhile_sublist _).subset hc, h⟩)
  · rintro (h | h)
    · exact .inl h
    · obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp h
      rcases (takeWhile_dropWhile_mem (fun t => t.cornerNames.isEmpty) ch c).mp hc with hc | hc
      · exact .inr (.inl (List.mem_flatMap.mpr ⟨c, hc, h⟩))
      · exact .inr (.inr (List.mem_flatMap.mpr ⟨c, hc, h⟩))

omit hd in
/-- The items of the trees before the clearing: those of the tree of the vertex and of the other trees. -/
theorem clearGrown_ritems {it : RItem} :
    it ∈ (r.clearGrown x).rtrees.flatMap RTree.ritems ↔
      it ∈ (r.hubTree x).ritems ∨ it ∈ (r.otherTrees x).flatMap RTree.ritems := by
  rw [Record.clearGrown_rtrees]
  have hp := (rtrees_perm_hub hs.hub_lt).flatMap_right RTree.ritems
  rw [hp.mem_iff, List.flatMap_cons, List.mem_append]

omit hd in
/-- **An old item of the re-rooted tree has the node of an item of the tree of the vertex.** -/
theorem cvTree_item_node {it : RItem} {inv : Bool} (h : CAtom.old it inv ∈ (r.cvTree x).oatoms) :
    ∃ it₀ ∈ (r.hubTree x).ritems, it₀.node = it.node := by
  have hu := cvTree_unren_mem hs hS h rfl (fun c h => by cases h)
  by_cases hb : r.freshKey ≤ it.key
  · simp only [CAtom.unren, if_pos hb] at hu
    exact ⟨_, mem_oatoms_ritems hu, RItem.unren_node _ _⟩
  · simp only [CAtom.unren, if_neg hb] at hu
    exact ⟨_, mem_oatoms_ritems hu, rfl⟩

/-- **An old leaf is shared after the clearing exactly when it was before.** -/
theorem clearVertex_shared (hS' : StageInv K letters (r.clearVertex x)) (q : ℕ) (hq : q < r.program.length) :
    Record.SharedLeaf K (r.clearVertex x) q ↔ Record.SharedLeaf K (r.clearGrown x) q := by
  have hprog : (r.clearVertex x).program = (r.clearGrown x).program := by
    rw [Record.clearVertex_program hd, Record.clearGrown_program_eq hd]
  have hws := Record.clearGrown_program_eq hd
  obtain ⟨more, hm, hmd⟩ := clearFaces_new_cups r ws x (splitCorners (chainToks ch gp)) r.faces (r.exprs, r.forms)
  have hex : (r.clearVertex x).exprs = r.exprs ++ more := by unfold Record.clearVertex; rw [hd]; exact hm
  have hex₀ : (r.clearGrown x).exprs = r.exprs := by unfold Record.clearGrown; rw [hd]
  have hI₀ : ∀ it ∈ (r.clearGrown x).allItems, it ∈ (r.clearGrown x).rtrees.flatMap RTree.ritems := by
    intro it hit
    have hit' : it ∈ r.allItems := by
      unfold Record.allItems at hit ⊢; rw [clearGrown_faces] at hit; exact hit
    rw [Record.clearGrown_rtrees]; exact hS.itemsOfTrees it hit'
  have hI' := hS'.itemsOfTrees
  obtain ⟨R₁, R₂, R₃⟩ := hubTok_reach hs hS hd
  -- an old item of the re-rooted tree reaching `q` is an item before the clearing reaching it
  have hold : ∀ (it : RItem) (inv : Bool), CAtom.old it inv ∈ (r.cvTree x).oatoms →
      ProgReach ws it.node q → ∃ p ∈ Record.itemNodes (r.clearGrown x), ProgReach ws p q := by
    intro it inv h hr
    obtain ⟨it₀, hit₀, hn⟩ := cvTree_item_node hs hS h
    refine ⟨it₀.node, (itemNodes_iff hI₀ _).mpr ⟨it₀, (clearGrown_ritems hs hS).mpr (.inl hit₀), rfl⟩, ?_⟩
    rw [hn]; exact hr
  -- an item of the tree of the vertex reaching `q` has an item of the chains reaching it
  have hhub : ∀ it₀ ∈ (r.hubTree x).ritems, ProgReach ws it₀.node q →
      ∃ p ∈ Record.itemNodes (r.clearVertex x), ProgReach ws p q := by
    intro it₀ hit₀ hr
    rw [RTree.ritems_oatoms] at hit₀
    obtain ⟨a₀, ha₀, e₀⟩ := List.mem_filterMap.mp hit₀
    cases a₀ with
    | old it₁ inv₁ =>
      simp only [oldItem, Option.some.injEq] at e₀
      subst e₀
      obtain ⟨a, ha, e⟩ := hub_atom_cv K hs hS ha₀
      cases a with
      | old it' inv' =>
        have hn : it'.node = it₁.node := by
          by_cases hb : r.freshKey ≤ it'.key
          · simp only [CAtom.unren, if_pos hb, CAtom.old.injEq] at e
            rw [← e.1, RItem.unren_node]
          · simp only [CAtom.unren, if_neg hb, CAtom.old.injEq] at e
            rw [e.1]
        obtain ⟨itN, A₁, inv'', A₂, htok⟩ := hubTok_atom_exists hs hS hd (mem_oatoms_ritems ha)
        have h₁ := R₁ itN _ htok it' inv'' (by simp)
        have hitN := (hubTok_item_iff K hs hS hd).mpr ⟨_, htok⟩
        refine ⟨itN.node, (itemNodes_iff hI' _).mpr ⟨itN, (clearVertex_ritems hs hS hd).mpr (.inr hitN), rfl⟩, ?_⟩
        rw [Record.clearVertex_program hd] at *
        exact h₁.trans (hn ▸ hr)
      | _ => simp [CAtom.unren] at e
    | _ => simp [oldItem] at e₀
  unfold Record.SharedLeaf Record.PortFree
  rw [hprog, hws]
  constructor
  · rintro ⟨⟨c, o, hl, hb, hpf⟩, hit⟩
    refine ⟨⟨c, o, hl, hb, ?_⟩, ?_⟩
    · intro p hp
      rw [hex₀] at hp
      rw [hex] at hpf
      exact hpf p (by rw [List.flatMap_append]; exact List.mem_append_left _ hp)
    · intro p hp hr
      obtain ⟨it, hit', rfl⟩ := (itemNodes_iff hI₀ p).mp hp
      rcases (clearGrown_ritems hs hS).mp hit' with h | h
      · obtain ⟨p', hp', hr'⟩ := hhub it h hr
        exact hit p' hp' hr'
      · exact hit it.node ((itemNodes_iff hI' _).mpr ⟨it, (clearVertex_ritems hs hS hd).mpr (.inl h), rfl⟩) hr
  · rintro ⟨⟨c, o, hl, hb, hpf⟩, hit⟩
    refine ⟨⟨c, o, hl, hb, ?_⟩, ?_⟩
    · intro p hp hr
      rw [hex, List.flatMap_append, List.mem_append] at hp
      rcases hp with hp | hp
      · rw [hex₀] at hpf; exact hpf p hp hr
      · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
        obtain ⟨p', a, i, hsec, rfl⟩ := hmd e he
        simp only [ENode.portRoots, List.mem_singleton] at hpe
        subst hpe
        obtain ⟨sec, hsec', hg⟩ := hsec
        have hg' : CTok.gap (some p) ∈ (r.hubTok x).map Prod.fst := by
          rw [hubTok_fst hs hS hd]; exact splitCorners_sub _ sec hsec' _ hg
        obtain ⟨⟨t, Ch⟩, htk, rfl⟩ := List.mem_map.mp hg'
        obtain ⟨it, inv, hG, hr'⟩ := R₃ p Ch htk q hq hr
        obtain ⟨p'', hp'', hr''⟩ := hold it inv hG hr'
        exact hit p'' hp'' hr''
    · intro p hp hr
      obtain ⟨it, hit', rfl⟩ := (itemNodes_iff hI' p).mp hp
      rcases (clearVertex_ritems hs hS hd).mp hit' with h | h
      · exact hit it.node ((itemNodes_iff hI₀ _).mpr ⟨it, (clearGrown_ritems hs hS).mpr (.inr h), rfl⟩) hr
      · obtain ⟨Ch, htok⟩ := (hubTok_item_iff K hs hS hd).mp h
        obtain ⟨it', inv', hG, hr'⟩ := R₂ it Ch htok q hq hr
        obtain ⟨p'', hp'', hr''⟩ := hold it' inv' hG hr'
        exact hit p'' hp'' hr''

end Hub

end SymPlGH.Paper.Section14Record
