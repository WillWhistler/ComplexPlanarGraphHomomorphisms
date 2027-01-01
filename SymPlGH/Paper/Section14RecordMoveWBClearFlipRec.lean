module

public import SymPlGH.Paper.Section14RecordMoveWBClearFlipTrees
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPush

/-!
# The record with a crossing read by the passage (proof of Theorem 14.10, `Clearing`)

When every crossing with the key `κ` is by the inverse passage on the node `p`, and the node `p'` reads the dual of
the string of `p`, the record with the crossing read by the passage on `p'` and its items renamed
(`Record.renameKey`) has the same trees of the diagram, the same legs of the items and the same strings of the
items: it keeps the invariants between the stages (`renameKey_stageInv`), the sound forms (`renameKey_formsSound`) and
describes the same states (`renameKey_denotesE`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

mutual
theorem RTree.KeyAt.ritems_node {κ p : ℕ} : ∀ {t : RTree}, t.KeyAt κ p →
    ∀ it ∈ t.ritems, it.key = κ → it.side.isSome → it.node = p
  | .equality cs, h => RForest.KeyAt.ritems_node (cs := cs) h
  | .crossing k q b c, h => by
    intro it hit hk hs
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · exact (h.1 hk).1
    · exact RTree.KeyAt.ritems_node h.2 it hit hk hs
    · exact (h.1 hk).1
  | .readout _ _ _ _, _ => by
    intro it hit _ hs
    simp only [RTree.ritems, List.mem_singleton] at hit
    subst hit; simp at hs
  | .corner _, _ => by intro it hit; simp [RTree.ritems] at hit
theorem RForest.KeyAt.ritems_node {κ p : ℕ} : ∀ {cs : RForest}, cs.KeyAt κ p →
    ∀ it ∈ cs.ritems, it.key = κ → it.side.isSome → it.node = p
  | .nil, _ => by intro it hit; simp [RForest.ritems] at hit
  | .cons t rest, h => by
    intro it hit hk hs
    simp only [RForest.ritems, List.mem_append] at hit
    rcases hit with hit | hit
    · exact RTree.KeyAt.ritems_node h.1 it hit hk hs
    · exact RForest.KeyAt.ritems_node h.2 it hit hk hs
end

mutual
theorem RTree.KeyAt.invOf {κ p : ℕ} : ∀ {t : RTree}, t.KeyAt κ p → ∀ b, t.invOf κ = some b → b = true
  | .equality cs, h => RForest.KeyAt.invOf (cs := cs) h
  | .crossing k q b' c, h => by
    intro b hb
    simp only [RTree.invOf] at hb
    split at hb
    · rename_i hk; cases hb; exact (h.1 hk).2
    · exact RTree.KeyAt.invOf h.2 b hb
  | .readout _ _ _ _, _ => by intro b hb; simp [RTree.invOf] at hb
  | .corner _, _ => by intro b hb; simp [RTree.invOf] at hb
theorem RForest.KeyAt.invOf {κ p : ℕ} : ∀ {cs : RForest}, cs.KeyAt κ p → ∀ b, cs.invOf κ = some b → b = true
  | .nil, _ => by intro b hb; simp [RForest.invOf] at hb
  | .cons t rest, h => by
    intro b hb
    simp only [RForest.invOf] at hb
    cases ht : t.invOf κ with
    | none => rw [ht] at hb; exact RForest.KeyAt.invOf h.2 b hb
    | some b' => rw [ht] at hb; cases hb; exact RTree.KeyAt.invOf h.1 _ ht
end

theorem headD_reduceOption_true {l : List (Option Bool)} (h : ∀ x ∈ l, ∀ b, x = some b → b = true)
    (hne : some true ∈ l) : l.reduceOption.headD false = true := by
  induction l with
  | nil => simp at hne
  | cons x l ih =>
    cases x with
    | none =>
      simp only [List.reduceOption_cons_of_none]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by simpa using hne)
    | some b =>
      simp only [List.reduceOption_cons_of_some, List.headD_cons]
      exact h _ List.mem_cons_self b rfl

theorem headD_reduceOption_map_false (l : List (Option Bool)) :
    (l.map fun o => o.map fun _ => false).reduceOption.headD false = false := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp_all

namespace Record

variable {K : RecordKit} {letters : List ℕ} {s : Record} {κ p p' : ℕ}

theorem rtrees_renameKey : (s.renameKey κ p').rtrees = s.rtrees.map (RTree.flipKey κ p') := by
  simp [Record.rtrees, Record.renameKey, List.map_flatMap, List.flatMap_map, Function.comp_def]

theorem trees_renameKey : (s.renameKey κ p').trees = s.trees.map (RTree.flipKey κ p') :=
  rtrees_renameKey

theorem faceReading_renameKey (f : List ℕ × List (List RItem) × ℕ) :
    Record.faceReading (f.1, f.2.1.map (List.map (renameItem κ p')), f.2.2) =
      (Record.faceReading f).map (renameItem κ p') := by
  simp [Record.faceReading, List.map_flatten, List.map_reverse]

theorem allItems_renameKey : (s.renameKey κ p').allItems = s.allItems.map (renameItem κ p') := by
  simp [Record.allItems, Record.renameKey, List.map_flatMap, List.flatMap_map, List.map_flatten, Function.comp_def]

theorem stretchItems_renameKey (d : ℕ) :
    (s.renameKey κ p').stretchItems d = (s.stretchItems d).map (renameItem κ p') := by
  unfold Record.stretchItems Record.renameKey
  simp only
  have key : ∀ l : List (ℕ × List (Bool × RTree)),
      (l.map fun s => (s.1, s.2.map fun t => (t.1, t.2.flipKey κ p'))).lookup d =
        (l.lookup d).map fun ts => ts.map fun t => (t.1, t.2.flipKey κ p') := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : d = a.1
      · simp [List.lookup, h]
      · have hb : (d == a.1) = false := by simpa using h
        simp only [List.map_cons, List.lookup, hb, ih]
  rw [key]
  cases s.stretches.lookup d with
  | none => rfl
  | some ts =>
    simp only [Option.map_some, Option.getD_some, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun t _ => RTree.ritems_flipKey κ p' t.2

/-- The hypotheses of the renaming: the node `p'` reads the dual of the string of `p`, and every crossing with the key
`κ` is by the inverse passage on `p`, one of them at least. -/
structure RenameOK (s : Record) (κ p p' : ℕ) : Prop where
  word : s.program.word p' = WordNode.dualWord (s.program.word p)
  lt : p' < s.program.length
  key : ∀ t ∈ s.rtrees, t.KeyAt κ p
  some : ∃ t ∈ s.rtrees, t.invOf κ = some true

variable (hS : StageInv K letters s) (hO : s.RenameOK κ p p')

include hS hO in
theorem renameItem_node_len {it : RItem} (hit : it ∈ s.allItems) :
    (s.program.word (renameItem κ p' it).node).length = (s.program.word it.node).length := by
  unfold renameItem
  split
  · rename_i h
    obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hit)
    have hn := RTree.KeyAt.ritems_node (hO.key t ht) it hit' h.1 h.2
    simp only
    rw [hO.word, length_dualWord', hn]
  · rfl

include hS hO in
theorem renameItem_legs (nm : Naming) {it : RItem} (hit : it ∈ s.allItems) :
    (renameItem κ p' it).legs s.program nm = it.legs s.program nm := by
  have hl := renameItem_node_len hS hO hit
  unfold RItem.legs
  rw [hl]
  unfold renameItem
  split <;> rfl

include hO in
theorem passOf_kappa : (s.rtrees.map (RTree.invOf κ)).reduceOption.headD false = true := by
  obtain ⟨t, ht, htk⟩ := hO.some
  refine headD_reduceOption_true (fun x hx b hb => ?_) (List.mem_map.mpr ⟨t, ht, htk⟩)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact RTree.KeyAt.invOf (hO.key u hu) b hb

include hS hO in
theorem renameItem_itemWord {it : RItem} (hit : it ∈ s.allItems) :
    (s.renameKey κ p').itemWord (renameItem κ p' it) = s.itemWord it := by
  unfold Record.itemWord
  rw [rtrees_renameKey, List.map_map]
  have hinv : ∀ k, (s.rtrees.map ((RTree.invOf k) ∘ (RTree.flipKey κ p'))) =
      if k = κ then (s.rtrees.map (RTree.invOf k)).map (fun o => o.map fun _ => false)
      else s.rtrees.map (RTree.invOf k) := by
    intro k
    split
    · rename_i hk
      simp only [List.map_map]
      exact List.map_congr_left fun t _ => by simp [Function.comp_def, RTree.invOf_flipKey, hk]
    · rename_i hk
      exact List.map_congr_left fun t _ => by simp [Function.comp_def, RTree.invOf_flipKey, hk]
  have hp : (s.renameKey κ p').program = s.program := rfl
  by_cases h : it.key = κ ∧ it.side.isSome
  · have hr : renameItem κ p' it = { it with node := p' } := ite_eq_left h
    obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hS.itemsOfTrees it hit)
    have hn := RTree.KeyAt.ritems_node (hO.key t ht) it hit' h.1 h.2
    rw [hr]
    simp only [hp]
    rw [hinv, ite_eq_left h.1, headD_reduceOption_map_false]
    rw [h.1, passOf_kappa hO]
    rcases it with ⟨key, side, node⟩
    simp only at hn h ⊢
    subst hn
    rcases side with _ | _ | _
    · simp at h
    · simp [crossWord, hO.word]
    · simp [crossWord, hO.word]
  · have hr : renameItem κ p' it = it := ite_eq_right h
    rw [hr]
    simp only [hp]
    by_cases hk : it.key = κ
    · have hs : it.side = none := by
        cases hsd : it.side with
        | none => rfl
        | some b => exact absurd ⟨hk, by simp [hsd]⟩ h
      rw [hs]
    · rw [hinv, ite_eq_right hk]

theorem crossingKeys_renameKey : (s.renameKey κ p').crossingKeys = s.crossingKeys := by
  unfold Record.crossingKeys
  rw [trees_renameKey, List.flatMap_map]
  exact List.flatMap_congr fun t _ => RTree.crossingKeys_flipKey κ p' t

theorem readoutKeys_renameKey : (s.renameKey κ p').readoutKeys = s.readoutKeys := by
  unfold Record.readoutKeys
  rw [trees_renameKey, List.flatMap_map]
  exact List.flatMap_congr fun t _ => RTree.readoutKeys_flipKey κ p' t

include hS hO in
/-- **The record with the crossing read by the passage keeps the invariants between the stages.** -/
theorem renameKey_stageInv : StageInv K letters (s.renameKey κ p') := by
  have hfmem : ∀ f ∈ (s.renameKey κ p').faces, ∃ g ∈ s.faces,
      f = (g.1, g.2.1.map (List.map (renameItem κ p')), g.2.2) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact ⟨g, hg, rfl⟩
  have hfaceItem : ∀ g ∈ s.faces, ∀ it ∈ Record.faceReading g, it ∈ s.allItems := by
    intro g hg it hit
    unfold Record.faceReading at hit
    exact List.mem_flatMap.mpr ⟨g, hg, (List.reverse_perm _).flatten.subset hit⟩
  have hcont : (s.renameKey κ p').faces.map (fun f => f.2.2) = s.faces.map fun f => f.2.2 := by
    simp [Record.renameKey, Function.comp_def]
  have hfst : (s.renameKey κ p').faces.flatMap Prod.fst = s.faces.flatMap Prod.fst := by
    simp [Record.renameKey, List.flatMap_map, Function.comp_def]
  have hreading : ∀ g ∈ s.faces, (Record.faceReading g).flatMap s.itemWord =
      (Record.faceReading (g.1, g.2.1.map (List.map (renameItem κ p')), g.2.2)).flatMap
        (s.renameKey κ p').itemWord := by
    intro g hg
    rw [faceReading_renameKey, List.flatMap_map]
    exact List.flatMap_congr fun it hit => (renameItem_itemWord hS hO (hfaceItem g hg it hit)).symm
  refine { hS with
    treesBelow := fun t ht => ?_
    fit := fun t ht => ?_
    keyed := ?_
    contentsFree := ?_
    contentItems := fun f hf => ?_
    stretchesKeyed := ?_
    facesNodup := ?_
    keysNodup := ?_
    mapsFree := fun fm hfm => ?_
    entriesStart := fun f hf a ha => ?_
    itemsOfTrees := fun it hit => ?_
    vertexLeaves := fun v hv => ?_
    stretchesShaded := fun st hst => ?_
    contentLetters := fun f hf => ?_
    belowSep := ?_
    contentWord := fun f hf => ?_ }
  · rw [trees_renameKey] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact RTree.nodesBelow_flipKey κ p' hO.lt u (hS.treesBelow u hu)
  · rw [trees_renameKey] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact RTree.readoutsFit_flipKey κ p' u (hS.fit u hu)
  · refine ⟨?_, fun i hi => ?_⟩
    · rw [allItems_renameKey, List.map_map]
      have : ((fun i : RItem => (i.key, i.side)) ∘ renameItem κ p') = fun i : RItem => (i.key, i.side) := by
        funext i; simp only [Function.comp_apply, renameItem]; split <;> rfl
      rw [this]; exact hS.keyed.1
    · rw [allItems_renameKey] at hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have h₀ := hS.keyed.2 j hj
      rw [crossingKeys_renameKey, readoutKeys_renameKey]
      unfold renameItem
      split <;> exact h₀
  · exact ⟨by rw [hcont]; exact hS.contentsFree.1, fun f hf => by
      obtain ⟨g, hg, rfl⟩ := hfmem f hf; exact hS.contentsFree.2 g hg⟩
  · obtain ⟨g, hg, rfl⟩ := hfmem f hf
    obtain ⟨its, h₁, h₂⟩ := hS.contentItems g hg
    refine ⟨its, h₁, ?_⟩
    rw [faceReading_renameKey, List.forall₂_map_left_iff]
    have key : ∀ (A : List RItem) (B : List (List Item)), (∀ it ∈ A, it ∈ s.allItems) →
        List.Forall₂ (fun (it : RItem) (l : List Item) =>
          (itemsWord s.program l).length = (s.program.word it.node).length) A B →
        List.Forall₂ (fun (it : RItem) (l : List Item) =>
          (itemsWord s.program l).length = (s.program.word (renameItem κ p' it).node).length) A B := by
      intro A B hA h
      induction h with
      | nil => exact .nil
      | cons hab _ ih =>
        refine .cons ?_ (ih fun it hit => hA it (List.mem_cons_of_mem _ hit))
        rw [renameItem_node_len hS hO (hA _ List.mem_cons_self)]; exact hab
    exact key _ _ (hfaceItem g hg) h₂
  · simp only [Record.renameKey, List.map_map, Function.comp_def, List.forall_mem_map]
    exact ⟨hS.stretchesKeyed.1, fun st hst => hS.stretchesKeyed.2 st hst⟩
  · obtain ⟨n1, n2, n3⟩ := hS.facesNodup
    refine ⟨by rw [hfst]; exact n1, fun f hf i hi => ?_, fun f hf => ?_⟩
    · obtain ⟨g, hg, rfl⟩ := hfmem f hf; exact n2 g hg i hi
    · obtain ⟨g, hg, rfl⟩ := hfmem f hf; simpa using n3 g hg
  · rw [rtrees_renameKey, List.flatMap_map]
    rw [List.flatMap_congr fun t _ => RTree.keys_flipKey κ p' t]
    exact hS.keysNodup
  · obtain ⟨a₁, a₂, a₃⟩ := hS.mapsFree fm hfm
    refine ⟨a₁, a₂, fun f hf => ?_⟩
    obtain ⟨g, hg, rfl⟩ := hfmem f hf; exact a₃ g hg
  · obtain ⟨g, hg, rfl⟩ := hfmem f hf
    simp only at ha
    rw [List.zip_map_right] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    rw [stretchItems_renameKey]
    exact (hS.entriesStart g hg b hb).map _
  · rw [allItems_renameKey] at hit
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hit
    rw [rtrees_renameKey, List.flatMap_map]
    obtain ⟨t, ht, hjt⟩ := List.mem_flatMap.mp (hS.itemsOfTrees j hj)
    exact List.mem_flatMap.mpr ⟨t, ht, by rw [RTree.ritems_flipKey]; exact List.mem_map_of_mem hjt⟩
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rcases hS.vertexLeaves u hu with h | h
    · left; show 0 < (u.2.flipKey κ p').leaves; rw [RTree.leaves_flipKey]; exact h
    · right; show u.2.flipKey κ p' = _; rw [h]; rfl
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hst
    exact hS.stretchesShaded u hu
  · obtain ⟨g, hg, rfl⟩ := hfmem f hf
    have h := hS.contentLetters g hg
    show (nodeValue K s g.2.2).tgt.map _ = _
    rw [h, faceReading_renameKey, List.flatMap_map]
    exact List.flatMap_congr fun it hit => by
      rw [renameItem_itemWord hS hO (hfaceItem g hg it hit)]
  · obtain ⟨b1, b2, b3⟩ := hS.belowSep
    have hb : (s.renameKey κ p').below = s.below := below_eq_of_exprs_wb rfl
    refine ⟨?_, ?_, fun f hf fm hfm hne x hx => ?_⟩
    · rw [hb, hcont]; exact b1
    · rw [hb]; exact b2
    · obtain ⟨g, hg, rfl⟩ := hfmem f hf
      rw [hb] at hx ⊢
      exact b3 g hg fm hfm hne x hx
  · obtain ⟨g, hg, rfl⟩ := hfmem f hf
    show (nodeValue K s g.2.2).tgt = _
    rw [hS.contentWord g hg]
    exact hreading g hg

include hO in
/-- **The record with the crossing read by the passage keeps the sound forms.** -/
theorem renameKey_formsSound {Kt : OpenKit} (hF : s.FormsSound K Kt) : (s.renameKey κ p').FormsSound K Kt := by
  refine ⟨hF.1, fun f hf => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  exact hF.2 g hg

theorem lookup_renameKey (d : ℕ) :
    ((s.renameKey κ p').stretches.lookup d).getD [] =
      ((s.stretches.lookup d).getD []).map fun t => (t.1, t.2.flipKey κ p') := by
  unfold Record.renameKey
  simp only
  induction s.stretches with
  | nil => rfl
  | cons a l ih =>
    by_cases h : d = a.1
    · simp [List.lookup, h]
    · have hb : (d == a.1) = false := by simpa using h
      simp only [List.map_cons, List.lookup, hb]
      exact ih

include hO in
theorem toCTree_renameKey_vertex (nm : Naming) {w : ℕ × RTree} (hw : w ∈ s.vertexTrees) :
    (w.2.flipKey κ p').toCTree s.program nm = w.2.toCTree s.program nm :=
  RTree.toCTree_flipKey κ p' hO.word w.2 (hO.key w.2 (List.mem_append_left _ (List.mem_map_of_mem hw)))

include hO in
theorem toCTree_renameKey_stretch (nm : Naming) {st : ℕ × List (Bool × RTree)} (hst : st ∈ s.stretches)
    {t : Bool × RTree} (ht : t ∈ st.2) : (t.2.flipKey κ p').toCTree s.program nm = t.2.toCTree s.program nm :=
  RTree.toCTree_flipKey κ p' hO.word t.2 (hO.key t.2 (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨st, hst, List.mem_map_of_mem ht⟩)))

include hO in
theorem strandTrees_renameKey (nm : Naming) : (s.renameKey κ p').strandTrees nm = s.strandTrees nm := by
  unfold Record.strandTrees
  simp only [Record.renameKey, List.map_map, List.flatMap_map]
  congr 1
  · exact List.map_congr_left fun w hw => by simp [toCTree_renameKey_vertex hO nm hw]
  · exact List.flatMap_congr fun st hst => List.map_congr_left fun t ht => by
      simp [toCTree_renameKey_stretch hO nm hst ht]

include hO in
theorem ctrees_renameKey (nm : Naming) : (s.renameKey κ p').ctrees nm = s.ctrees nm := by
  rw [Record.ctrees_eq, Record.ctrees_eq, strandTrees_renameKey hO]

include hS hO in
theorem readingLegs_renameKey (nm : Naming) {l : List RItem} (hl : ∀ it ∈ l, it ∈ s.allItems) :
    readingLegs s.program nm (l.map (renameItem κ p')) = readingLegs s.program nm l := by
  unfold readingLegs
  rw [List.flatMap_map]
  exact List.flatMap_congr fun it hit => renameItem_legs hS hO nm (hl it hit)

theorem forall₂_imp_left_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a ∈ l, ∀ b, R a b → S a b) → List.Forall₂ S l m
  | _, _, .nil, _ => .nil
  | _, _, .cons h r, H => .cons (H _ List.mem_cons_self _ h)
      (forall₂_imp_left_mem r fun a ha b h => H a (List.mem_cons_of_mem _ ha) b h)

theorem forall₂_imp_right_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m → (∀ a, ∀ b ∈ m, R a b → S a b) → List.Forall₂ S l m
  | _, _, .nil, _ => .nil
  | _, _, .cons h r, H => .cons (H _ _ List.mem_cons_self h)
      (forall₂_imp_right_mem r fun a b hb h => H a b (List.mem_cons_of_mem _ hb) h)

include hS hO in
/-- **The record with the crossing read by the passage describes the same states.** -/
theorem renameKey_denotesE {Kt : OpenKit} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {nm : Naming}
    {e : Dt ≃ Fin s.graph.count} {st : OState Dt} (hD : DenotesE Kt K s nm e st) :
    DenotesE Kt K (s.renameKey κ p') nm e st := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfr, ⟨outer, inner, hfaces, ⟨ds₀, hp, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlegs, hcor⟩ := hD
  have hfaceItem : ∀ g ∈ s.faces, ∀ it ∈ Record.faceReading g, it ∈ s.allItems := by
    intro g hg it hit
    unfold Record.faceReading at hit
    exact List.mem_flatMap.mpr ⟨g, hg, (List.reverse_perm _).flatten.subset hit⟩
  have hentItem : ∀ g ∈ s.faces, ∀ its ∈ g.2.1, ∀ it ∈ its, it ∈ s.allItems := fun g hg its hits it hit =>
    List.mem_flatMap.mpr ⟨g, hg, List.mem_flatten.mpr ⟨its, hits, hit⟩⟩
  have hFM : ∀ g ∈ s.faces, ∀ {ds : List Dt} {Rm : List ℕ → ℂ} {rd : List Decision.Even.Open.Item}
      {entry : Dt → Dt → List Decision.Even.Open.Item} {ltr : ℕ → Letter},
      FaceMatch K s nm e entry ltr g ds Rm rd →
      FaceMatch K (s.renameKey κ p') nm e entry ltr (g.1, g.2.1.map (List.map (renameItem κ p')), g.2.2) ds Rm rd := by
    intro g hg ds Rm rd entry ltr hm
    obtain ⟨h₁, j, t, hj, ht, hv⟩ := hm
    have hrl : readingLegs (s.renameKey κ p').program nm
        (Record.faceReading (g.1, g.2.1.map (List.map (renameItem κ p')), g.2.2)) =
        readingLegs s.program nm (Record.faceReading g) := by
      rw [faceReading_renameKey]; exact readingLegs_renameKey hS hO nm (hfaceItem g hg)
    refine ⟨?_, j, t, hj, by rw [hrl]; exact ht, fun l hl => by rw [hrl] at hl; exact hv l hl⟩
    show List.Forall₂ _ _ (g.2.1.map (List.map (renameItem κ p')))
    rw [List.forall₂_map_right_iff]
    refine forall₂_imp_right_mem h₁ fun ww its hits h => ?_
    rw [h]
    show _ = (readingLegs s.program nm (its.map (renameItem κ p'))).map Sum.inl
    rw [readingLegs_renameKey hS hO nm (hentItem g hg its hits)]
  refine ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, ?_⟩, fun y => ?_, ⟨(outer.1, outer.2.1.map
    (List.map (renameItem κ p')), outer.2.2), inner.map fun f =>
    (f.1, f.2.1.map (List.map (renameItem κ p')), f.2.2), ?_, ⟨ds₀, hp, ?_⟩, ws, hwp, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · show List.Forall₂ _ vs (s.vertexTrees.map fun v => (v.1, v.2.flipKey κ p'))
    rw [List.forall₂_map_right_iff]
    refine forall₂_imp_right_mem hvf fun v w hw h => ?_
    show _ ∧ CTree.Matches Kt _ v.tree ((w.2.flipKey κ p').toCTree s.program nm)
    rw [toCTree_renameKey_vertex hO nm hw]; exact h
  · rw [lookup_renameKey, List.forall₂_map_right_iff]
    have hfy := hfr y
    cases hl : s.stretches.lookup (e y).val with
    | none => rw [hl] at hfy; simpa using hfy
    | some ts =>
      rw [hl] at hfy
      simp only [Option.getD_some] at hfy ⊢
      obtain ⟨l₁, l₂, eq, -⟩ := List.lookup_eq_some_iff.mp hl
      have hst : ((e y).val, ts) ∈ s.stretches := by rw [eq]; simp
      refine forall₂_imp_right_mem hfy fun f t ht h => ?_
      show _ ∧ CTree.Matches Kt _ f.2 ((t.2.flipKey κ p').toCTree s.program nm)
      rw [toCTree_renameKey_stretch hO nm hst ht]; exact h
  · show s.faces.map _ = _
    rw [hfaces]; rfl
  · exact hFM outer (by rw [hfaces]; exact List.mem_cons_self) hfo
  · rw [List.forall₂_map_left_iff]
    exact forall₂_imp_left_mem hwf fun f hf w h => hFM f (by rw [hfaces]; exact List.mem_cons_of_mem _ hf) h
  · rw [strandTrees_renameKey hO]; exact hlet
  · intro t ht o ho
    rw [rtrees_renameKey] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    rw [RTree.readoutLeaves_flipKey] at ho
    exact hro u hu o ho
  · rw [ctrees_renameKey hO]; exact hlegs
  · rw [ctrees_renameKey hO]; exact hcor

end Record

end SymPlGH.Paper.Section14Record
