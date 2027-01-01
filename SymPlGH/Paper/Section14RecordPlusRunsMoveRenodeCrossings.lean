module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveSwapSides
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelJoins
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeSlotLayout

/-!
# Fresh crossings re-noded by the inverse passage keep the runs (Lemma 14.39(d): a regrouping)

A record may end in a list of fresh crossings, one tree each: the crossing with the key `κ` on the node `p`, its near
side reading `p` as the flag `v` says (the passage inverse when `v` is false). Re-noding them (`Record.renoded`)
puts each by the inverse passage, on the node `m`: `p` itself when `v` is true, a node written as the dual `p^∨`
when `v` is false. The near side of the new crossing reads what the far side of the old one read, and conversely, so
the items of the readings with these keys change sides (`renodeItem`). The program, the expressions and the contents
stay. This is a renaming of the letters (`Record.SwapSpot`), the new nodes `p^∨` occurring only at the two sides of
their own crossings, and it keeps the runs of the diagram (`Record.renoded_runLink`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The re-noded record -/

/-- **An old fresh crossing**: the key, the node `p`, the inverse passage when the flag `v` is false. Entries are
`(κ, p, v, m)`. -/
def rnOldTree (e : ℕ × ℕ × Bool × ℕ) : ℕ × RTree := (0, .crossing e.1 e.2.1 (!e.2.2.1) (.equality .nil))

/-- **A re-noded crossing**: the key, the new node `m`, the inverse passage. -/
def rnNewTree (e : ℕ × ℕ × Bool × ℕ) : ℕ × RTree := (0, .crossing e.1 e.2.2.2 true (.equality .nil))

/-- **An item of a reading after the re-noding**: at a key of the list, a side item changes sides and names the new
node; other items stay. -/
def renodeItem (es : List (ℕ × ℕ × Bool × ℕ)) (it : RItem) : RItem :=
  match (es.map fun e => (e.1, e.2.2.2)).lookup it.key, it.side with
  | some m, some s => ⟨it.key, some (!s), m⟩
  | _, _ => it

/-- **The record with its fresh crossings re-noded**: the vertex trees `A` followed by the re-noded crossings, the
readings with the items of their keys changed. -/
def Record.renoded (r : Record) (A : List (ℕ × RTree)) (es : List (ℕ × ℕ × Bool × ℕ)) : Record :=
  { r with
    vertexTrees := A ++ es.map rnNewTree
    faces := r.faces.map fun f => (f.1, f.2.1.map (List.map (renodeItem es)), f.2.2) }

/-! ## Lists -/

theorem lookup_none_rn {β : Type} {k : ℕ} : ∀ {l : List (ℕ × β)}, k ∉ l.map Prod.fst → l.lookup k = none
  | [], _ => rfl
  | (a, b) :: l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : (k == a) = false := by simpa using h.1
    simp only [List.lookup, this]
    exact lookup_none_rn h.2

theorem lookup_some_rn {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {b : β}, (l.map Prod.fst).Nodup →
    (k, b) ∈ l → l.lookup k = some b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (j, c) :: l, k, b, hnd, h => by
    rcases List.mem_cons.mp h with he | hm
    · cases he; simp [List.lookup]
    · have hkj : k ≠ j := by
        intro e; subst e
        exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨(k, b), hm, rfl⟩)
      have : (k == j) = false := by simpa using hkj
      simp only [List.lookup, this]
      exact lookup_some_rn (List.nodup_cons.mp hnd).2 hm

theorem lookup_append_rn {β : Type} (k : ℕ) : ∀ (l₁ l₂ : List (ℕ × β)),
    (l₁ ++ l₂).lookup k = (l₁.lookup k).or (l₂.lookup k)
  | [], l₂ => by simp [List.lookup]
  | (a, b) :: l₁, l₂ => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_append_rn k l₁ l₂

theorem crossKN_key_rn {t : RTree} {x : ℕ × ℕ} (h : x ∈ t.crossingsKN) : x.1 ∈ t.keys := by
  have h1 : x.1 ∈ t.crossingsKN.map Prod.fst := List.mem_map.mpr ⟨x, h, rfl⟩
  rw [RTree.crossingKeys_map] at h1
  exact (RTree.keys_perm_cross_read t).mem_iff.mpr (List.mem_append_left _ h1)

theorem crossKI_key_rn {t : RTree} {κ : ℕ} (h : κ ∈ t.crossingsKI.map Prod.fst) : κ ∈ t.keys := by
  rw [← RTree.keys_crossings] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact crossKN_key_rn hx

theorem readKND_key_rn {t : RTree} {x : ℕ × ℕ × ℕ} (h : x ∈ t.readoutsKND) : x.1 ∈ t.keys := by
  have h1 : x.1 ∈ t.readoutsKND.map Prod.fst := List.mem_map.mpr ⟨x, h, rfl⟩
  rw [RTree.readoutKeys_map] at h1
  exact (RTree.keys_perm_cross_read t).mem_iff.mpr (List.mem_append_right _ h1)

theorem old_KN (es : List (ℕ × ℕ × Bool × ℕ)) :
    ((es.map rnOldTree).map Prod.snd).flatMap RTree.crossingsKN = es.map fun e => (e.1, e.2.1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, ih]
    simp [rnOldTree, RTree.crossingsKN, RForest.crossingsKN]

theorem new_KN (es : List (ℕ × ℕ × Bool × ℕ)) :
    ((es.map rnNewTree).map Prod.snd).flatMap RTree.crossingsKN = es.map fun e => (e.1, e.2.2.2) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, ih]
    simp [rnNewTree, RTree.crossingsKN, RForest.crossingsKN]

theorem old_KI (es : List (ℕ × ℕ × Bool × ℕ)) :
    ((es.map rnOldTree).map Prod.snd).flatMap RTree.crossingsKI = es.map fun e => (e.1, !e.2.2.1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, ih]
    simp [rnOldTree, RTree.crossingsKI, RForest.crossingsKI]

theorem new_KI (es : List (ℕ × ℕ × Bool × ℕ)) :
    ((es.map rnNewTree).map Prod.snd).flatMap RTree.crossingsKI = es.map fun e => (e.1, true) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, ih]
    simp [rnNewTree, RTree.crossingsKI, RForest.crossingsKI]

theorem old_RO (es : List (ℕ × ℕ × Bool × ℕ)) :
    ((es.map rnOldTree).map Prod.snd).flatMap RTree.readoutsKND = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, ih]
    simp [rnOldTree, RTree.readoutsKND, RForest.readoutsKND]

theorem new_RO (es : List (ℕ × ℕ × Bool × ℕ)) :
    ((es.map rnNewTree).map Prod.snd).flatMap RTree.readoutsKND = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, ih]
    simp [rnNewTree, RTree.readoutsKND, RForest.readoutsKND]

/-! ## The re-noding as a renaming of the letters -/

section Renode

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {r : Record} {A : List (ℕ × RTree)} {es : List (ℕ × ℕ × Bool × ℕ)} {n₀ : ℕ}

/-- The other trees: the vertex trees before the fresh crossings and the trees of the stretches. -/
abbrev rnOther (r : Record) (A : List (ℕ × RTree)) : List RTree :=
  A.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd

/-- The nodes written for the re-noding are not old. -/
abbrev rnOld (r : Record) (es : List (ℕ × ℕ × Bool × ℕ)) (q : ℕ) : Prop :=
  q < r.program.length ∧ ∀ e ∈ es, e.2.2.1 = false → q ≠ e.2.2.2

theorem rn_crossingItems (hvt : r.vertexTrees = A ++ es.map rnOldTree) :
    Record.crossingItems r = (A.map Prod.snd).flatMap RTree.crossingsKN ++ es.map (fun e => (e.1, e.2.1)) ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKN := by
  unfold Record.crossingItems Record.trees
  rw [hvt, List.map_append, List.flatMap_append, List.flatMap_append, old_KN]

theorem rn_crossingItems' :
    Record.crossingItems (r.renoded A es) = (A.map Prod.snd).flatMap RTree.crossingsKN ++
      es.map (fun e => (e.1, e.2.2.2)) ++ (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKN := by
  unfold Record.crossingItems Record.trees
  simp only [Record.renoded]
  rw [List.map_append, List.flatMap_append, List.flatMap_append, new_KN]

theorem rn_crossingInvs (hvt : r.vertexTrees = A ++ es.map rnOldTree) :
    Record.crossingInvs r = (A.map Prod.snd).flatMap RTree.crossingsKI ++ es.map (fun e => (e.1, !e.2.2.1)) ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI := by
  unfold Record.crossingInvs Record.trees
  rw [hvt, List.map_append, List.flatMap_append, List.flatMap_append, old_KI]

theorem rn_crossingInvs' :
    Record.crossingInvs (r.renoded A es) = (A.map Prod.snd).flatMap RTree.crossingsKI ++
      es.map (fun e => (e.1, true)) ++ (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI := by
  unfold Record.crossingInvs Record.trees
  simp only [Record.renoded]
  rw [List.map_append, List.flatMap_append, List.flatMap_append, new_KI]

theorem rn_readoutItems (hvt : r.vertexTrees = A ++ es.map rnOldTree) :
    Record.readoutItems r = (rnOther r A).flatMap RTree.readoutsKND := by
  unfold Record.readoutItems Record.trees
  rw [hvt, List.map_append, List.flatMap_append, List.flatMap_append, old_RO, List.append_nil, List.flatMap_append]

theorem rn_readoutItems' :
    Record.readoutItems (r.renoded A es) = (rnOther r A).flatMap RTree.readoutsKND := by
  unfold Record.readoutItems Record.trees
  simp only [Record.renoded]
  rw [List.map_append, List.flatMap_append, List.flatMap_append, new_RO, List.append_nil, List.flatMap_append]

theorem rn_getD (f : ℕ) : (r.renoded A es).faces.getD f ([], [], 0) =
    ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).2.1.map (List.map (renodeItem es)),
      (r.faces.getD f ([], [], 0)).2.2) := by
  simp only [Record.renoded, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases r.faces[f]? <;> rfl

theorem rn_allItems : (r.renoded A es).allItems = r.allItems.map (renodeItem es) := by
  simp only [Record.allItems, Record.renoded, List.flatMap_map, List.map_flatMap, List.map_flatten]

theorem rn_same : Record.SameContents r (r.renoded A es) :=
  ⟨rfl, rfl, by simp [Record.renoded], fun f => by unfold Record.faceContent; rw [rn_getD], rfl⟩

/-- The hypotheses of the re-noding. -/
structure RenodeSpot (Cat : PlusCatalogue P) (r : Record) (A : List (ℕ × RTree)) (es : List (ℕ × ℕ × Bool × ℕ))
    (n₀ : ℕ) : Prop where
  vt : r.vertexTrees = A ++ es.map rnOldTree
  nd : (es.map Prod.fst).Nodup
  fresh : ∀ e ∈ es, ∀ t ∈ rnOther r A, e.1 ∉ t.keys
  node : ∀ e ∈ es, (e.2.2.1 = true ∧ e.2.2.2 = e.2.1) ∨
    (e.2.2.1 = false ∧ e.2.1 < e.2.2.2 ∧ e.2.2.2 < r.program.length ∧ r.program.getD e.2.2.2 .empty = .dual e.2.1)
  minj : ∀ e ∈ es, ∀ e' ∈ es, e.2.2.1 = false → e'.2.2.1 = false → e.2.2.2 = e'.2.2.2 → e = e'
  items : ∀ it ∈ r.allItems, ∀ e ∈ es, it.key = e.1 → it.side.isSome → it.node = e.2.1
  backward : Backward r.program
  flat : Cat.FlatCat
  lo : ∀ e ∈ es, e.2.1 < n₀
  hi : ∀ e ∈ es, e.2.2.1 = false → n₀ ≤ e.2.2.2
  low : ∀ t ∈ rnOther r A, (∀ x ∈ t.crossingsKN, x.2 < n₀) ∧ ∀ x ∈ t.readoutsKND, x.2.1 < n₀

namespace RenodeSpot

variable (H : RenodeSpot Cat r A es n₀)
include H

theorem key_inj {e e' : ℕ × ℕ × Bool × ℕ} (he : e ∈ es) (he' : e' ∈ es) (h : e.1 = e'.1) : e = e' :=
  List.inj_on_of_nodup_map H.nd he he' h

theorem other_KN {κ x : ℕ} (h : (κ, x) ∈ (rnOther r A).flatMap RTree.crossingsKN) : κ ∉ es.map Prod.fst := by
  intro hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
  exact H.fresh e he t ht (crossKN_key_rn hx)

theorem other_RO {κ x d : ℕ} (h : (κ, x, d) ∈ (rnOther r A).flatMap RTree.readoutsKND) : κ ∉ es.map Prod.fst := by
  intro hk
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
  exact H.fresh e he t ht (readKND_key_rn hx)

theorem other_KI_none {κ : ℕ} (hκ : κ ∈ es.map Prod.fst) :
    ((A.map Prod.snd).flatMap RTree.crossingsKI).lookup κ = none ∧
      ((r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI).lookup κ = none := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hκ
  constructor <;> refine lookup_none_rn fun hm => ?_ <;>
    obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm <;>
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx <;>
    exact H.fresh e he t (by simp [rnOther, ht]) (crossKI_key_rn (by rw [← hx1]; exact List.mem_map.mpr ⟨x, hxt, rfl⟩))

theorem mem_CI {κ x : ℕ} : (κ, x) ∈ Record.crossingItems r ↔
    (κ, x) ∈ (rnOther r A).flatMap RTree.crossingsKN ∨ ∃ e ∈ es, e.1 = κ ∧ e.2.1 = x := by
  rw [rn_crossingItems H.vt]
  simp only [rnOther, List.flatMap_append, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)

theorem mem_CI' {κ x : ℕ} : (κ, x) ∈ Record.crossingItems (r.renoded A es) ↔
    (κ, x) ∈ (rnOther r A).flatMap RTree.crossingsKN ∨ ∃ e ∈ es, e.1 = κ ∧ e.2.2.2 = x := by
  rw [rn_crossingItems']
  simp only [rnOther, List.flatMap_append, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)

theorem lookup_mem {e : ℕ × ℕ × Bool × ℕ} (he : e ∈ es) :
    (Record.crossingInvs r).lookup e.1 = some (!e.2.2.1) ∧
      (Record.crossingInvs (r.renoded A es)).lookup e.1 = some true := by
  have hk : e.1 ∈ es.map Prod.fst := List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨h1, h2⟩ := H.other_KI_none hk
  have hnd1 : ((es.map fun e => (e.1, !e.2.2.1)).map Prod.fst).Nodup := by rw [List.map_map]; exact H.nd
  have hnd2 : ((es.map fun e => (e.1, true)).map Prod.fst).Nodup := by rw [List.map_map]; exact H.nd
  rw [rn_crossingInvs H.vt, rn_crossingInvs', lookup_append_rn, lookup_append_rn, lookup_append_rn,
    lookup_append_rn, h1, lookup_some_rn hnd1 (List.mem_map.mpr ⟨e, he, rfl⟩),
    lookup_some_rn hnd2 (List.mem_map.mpr ⟨e, he, rfl⟩)]
  exact ⟨rfl, rfl⟩

theorem lookup_not {κ : ℕ} (hκ : κ ∉ es.map Prod.fst) :
    (Record.crossingInvs (r.renoded A es)).lookup κ = (Record.crossingInvs r).lookup κ := by
  have n1 : (es.map fun e => (e.1, !e.2.2.1)).lookup κ = none :=
    lookup_none_rn (by rw [List.map_map]; exact hκ)
  have n2 : (es.map fun e => (e.1, true)).lookup κ = none :=
    lookup_none_rn (by rw [List.map_map]; exact hκ)
  rw [rn_crossingInvs H.vt, rn_crossingInvs', lookup_append_rn, lookup_append_rn, lookup_append_rn,
    lookup_append_rn, n1, n2]

theorem itemLen_node {e : ℕ × ℕ × Bool × ℕ} (he : e ∈ es) :
    Record.itemLen Cat r e.2.2.2 = Record.itemLen Cat r e.2.1 := by
  rcases H.node e he with ⟨-, h⟩ | ⟨-, hlt, hl, hd⟩
  · rw [h]
  · have hw : r.program.word e.2.2.2 = WordNode.dualWord (r.program.word e.2.1) := by
      have hn : r.program[e.2.2.2] = .dual e.2.1 := by rw [List.getD_eq_getElem _ _ hl] at hd; exact hd
      exact word_dual r.program _ hl _ hlt hn
    unfold Record.itemLen
    rw [hw, PlusCatalogue.flatW, Cat.flatMap_wl_dualWord]
    simp [PlusCatalogue.flatW, WordNode.dualWord]

/-- An old node occurs at a side of a re-noded crossing where it occurred at the other side before. -/
theorem portOccs_node {e : ℕ × ℕ × Bool × ℕ} (he : e ∈ es) {q : ℕ} (hq : rnOld r es q) {c : ℕ} (hc : c < 2)
    (kd : ℕ × Bool) :
    kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program e.2.2.2, Record.sideDual (r.renoded A es) e.1 (1 - c)) ↔
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q)
        (Cat.flatAddr r.program e.2.1, Record.sideDual r e.1 c) := by
  obtain ⟨l1, l2⟩ := H.lookup_mem he
  obtain ⟨s0, s1⟩ := sideDual_of_lookup l1
  obtain ⟨s0', s1'⟩ := sideDual_of_lookup l2
  rcases H.node e he with ⟨hv, hm⟩ | ⟨hv, hlt, hl, hd⟩
  · rw [hm]
    rcases c with _ | _ | c
    · simp only [Nat.sub_zero, s1', s0, hv, Bool.not_not]
    · simp only [Nat.sub_self, s0', s1, hv]
    · omega
  · have hqm : q ≠ e.2.2.2 := hq.2 e he hv
    rcases c with _ | _ | c
    · simp only [Nat.sub_zero, s1', s0, hv, Bool.not_false]
      exact portOccs_dual_node H.flat H.backward hl hq.1 (Ne.symm hqm)
        (by rw [List.getD_eq_getElem _ _ hl] at hd; rw [List.getElem?_eq_getElem hl, hd]) kd
    · simp only [Nat.sub_self, s0', s1, hv, Bool.not_true, Bool.not_false]
      rw [(H.flat r.program H.backward _ hl q hq.1).2.1 _ hd, if_neg (Ne.symm hqm), List.nil_append]
    · omega

/-! ### The readings -/

omit H in
theorem key_mem_allItems {f : ℕ} {it : RItem} (hit : it ∈ Record.faceReading (r.faces.getD f ([], [], 0))) :
    it ∈ r.allItems := by
  by_cases hlt : f < r.faces.length
  · rw [List.getD_eq_getElem _ _ hlt] at hit
    unfold Record.allItems
    refine List.mem_flatMap.mpr ⟨_, List.getElem_mem hlt, ?_⟩
    unfold Record.faceReading at hit
    rw [List.mem_flatten] at hit ⊢
    obtain ⟨l, hl, hil⟩ := hit
    exact ⟨l, List.mem_reverse.mp hl, hil⟩
  · rw [List.getD_eq_default _ _ (by omega)] at hit
    simp [Record.faceReading] at hit

theorem renodeItem_of_mem {it : RItem} (hit : it ∈ r.allItems) :
    (it.key ∈ es.map Prod.fst ∧ ∃ e ∈ es, ∃ s, e.1 = it.key ∧ it.side = some s ∧ it.node = e.2.1 ∧
        renodeItem es it = ⟨it.key, some (!s), e.2.2.2⟩) ∨
      ((it.key ∉ es.map Prod.fst ∨ it.side = none) ∧ renodeItem es it = it) := by
  have hnd : ((es.map fun e => (e.1, e.2.2.2)).map Prod.fst).Nodup := by rw [List.map_map]; exact H.nd
  by_cases hk : it.key ∈ es.map Prod.fst
  · obtain ⟨e, he, hek⟩ := List.mem_map.mp hk
    have hl : (es.map fun e => (e.1, e.2.2.2)).lookup it.key = some e.2.2.2 :=
      lookup_some_rn hnd (List.mem_map.mpr ⟨e, he, by rw [hek]⟩)
    cases hs : it.side with
    | none => exact .inr ⟨.inr rfl, by unfold renodeItem; rw [hl, hs]⟩
    | some s =>
      exact .inl ⟨hk, e, he, s, hek, rfl, H.items it hit e he hek.symm (by rw [hs]; rfl),
        by unfold renodeItem; rw [hl, hs]⟩
  · have hl : (es.map fun e => (e.1, e.2.2.2)).lookup it.key = none :=
      lookup_none_rn (by rw [List.map_map]; exact hk)
    exact .inr ⟨.inl hk, by unfold renodeItem; rw [hl]⟩

theorem slots (f : ℕ) : Record.readingSlots Cat (r.renoded A es) f =
    (Record.readingSlots Cat r f).map (sideSwapSlot (es.map Prod.fst)) := by
  unfold Record.readingSlots
  rw [rn_getD]
  have hR : Record.faceReading ((r.faces.getD f ([], [], 0)).1,
      (r.faces.getD f ([], [], 0)).2.1.map (List.map (renodeItem es)), (r.faces.getD f ([], [], 0)).2.2) =
      (Record.faceReading (r.faces.getD f ([], [], 0))).map (renodeItem es) := by
    unfold Record.faceReading
    simp [List.map_flatten, List.map_reverse]
  rw [hR, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun it hit => ?_
  have hlen : Record.itemLen Cat (r.renoded A es) = Record.itemLen Cat r := rfl
  rcases H.renodeItem_of_mem (RenodeSpot.key_mem_allItems hit) with ⟨hk, e, he, s, hek, hs, hn, hr⟩ | ⟨hk, hr⟩
  · rw [hr, hlen, List.map_map]
    simp only [hn, ← H.itemLen_node he]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, sideSwapSlot, RItem.sideCode, hs]
    cases s <;> simp [sideSwapCode_of_mem hk, nearSide, farSide]
  · rw [hr, hlen, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply, sideSwapSlot]
    rcases hk with hk | hk
    · rw [sideSwapCode_of_not_mem hk]
    · rw [sideSwapCode_of_ge _ _ (by simp [RItem.sideCode, hk, readSide])]

/-! ### The shared leaves -/

theorem reach_node {e : ℕ × ℕ × Bool × ℕ} (he : e ∈ es) {q : ℕ} (hq : ∃ c o, r.program.getD q .empty = .letter c o) :
    ProgReach r.program e.2.2.2 q ↔ ProgReach r.program e.2.1 q := by
  rcases H.node e he with ⟨-, hm⟩ | ⟨-, -, -, hd⟩
  · rw [hm]
  · constructor
    · intro h
      cases h with
      | refl => obtain ⟨c, o, hl⟩ := hq; rw [hd] at hl; cases hl
      | catL hn _ => rw [hd] at hn; cases hn
      | catR hn _ => rw [hd] at hn; cases hn
      | dual hn hr => rw [hd] at hn; cases hn; exact hr
    · exact fun h => ProgReach.dual hd h

theorem itemNodes_fwd {Q : ℕ} (h : Q ∈ Record.itemNodes (r.renoded A es)) :
    Q ∈ Record.itemNodes r ∨ ∃ e ∈ es, Q = e.2.2.2 := by
  unfold Record.itemNodes at h ⊢
  simp only [List.mem_append, List.mem_map] at h ⊢
  rcases h with (⟨it, hit, rfl⟩ | ⟨⟨k, x⟩, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · have hit' : it ∈ (r.allItems).map (renodeItem es) := by rw [← rn_allItems]; exact hit
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit'
    rcases H.renodeItem_of_mem hit₀ with ⟨-, e, he, s, -, -, -, hr⟩ | ⟨-, hr⟩
    · rw [hr]; exact .inr ⟨e, he, rfl⟩
    · rw [hr]; exact .inl (.inl (.inl ⟨it₀, hit₀, rfl⟩))
  · rcases H.mem_CI'.mp hx with h | ⟨e, he, -, rfl⟩
    · exact .inl (.inl (.inr ⟨(k, x), H.mem_CI.mpr (.inl h), rfl⟩))
    · exact .inr ⟨e, he, rfl⟩
  · refine .inl (.inr ⟨x, ?_, rfl⟩)
    rw [rn_readoutItems H.vt]; rw [rn_readoutItems'] at hx; exact hx

theorem itemNodes_bwd {Q : ℕ} (h : Q ∈ Record.itemNodes r) :
    Q ∈ Record.itemNodes (r.renoded A es) ∨ ∃ e ∈ es, Q = e.2.1 := by
  unfold Record.itemNodes at h ⊢
  simp only [List.mem_append, List.mem_map] at h ⊢
  rcases h with (⟨it, hit, rfl⟩ | ⟨⟨k, x⟩, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · rcases H.renodeItem_of_mem hit with ⟨-, e, he, s, -, -, hn, -⟩ | ⟨-, hr⟩
    · exact .inr ⟨e, he, hn⟩
    · refine .inl (.inl (.inl ⟨it, ?_, rfl⟩))
      have : renodeItem es it ∈ (r.renoded A es).allItems := by
        rw [rn_allItems]; exact List.mem_map.mpr ⟨it, hit, rfl⟩
      rwa [hr] at this
  · rcases H.mem_CI.mp hx with h | ⟨e, he, -, rfl⟩
    · exact .inl (.inl (.inr ⟨(k, x), H.mem_CI'.mpr (.inl h), rfl⟩))
    · exact .inr ⟨e, he, rfl⟩
  · refine .inl (.inr ⟨x, ?_, rfl⟩)
    rw [rn_readoutItems']; rw [rn_readoutItems H.vt] at hx; exact hx

theorem shared (q : ℕ) : Record.SharedLeaf K (r.renoded A es) q ↔ Record.SharedLeaf K r q := by
  refine Record.sharedLeaf_iff_of_reach (K := K) (r := r) (r' := r.renoded A es) rfl rfl (fun q hq => ?_) q
  have hNew : ∀ e ∈ es, e.2.2.2 ∈ Record.itemNodes (r.renoded A es) := fun e he => by
    unfold Record.itemNodes; simp only [List.mem_append, List.mem_map]
    exact .inl (.inr ⟨(e.1, e.2.2.2), H.mem_CI'.mpr (.inr ⟨e, he, rfl, rfl⟩), rfl⟩)
  have hOldN : ∀ e ∈ es, e.2.1 ∈ Record.itemNodes r := fun e he => by
    unfold Record.itemNodes; simp only [List.mem_append, List.mem_map]
    exact .inl (.inr ⟨(e.1, e.2.1), H.mem_CI.mpr (.inr ⟨e, he, rfl, rfl⟩), rfl⟩)
  constructor
  · rintro ⟨Q, hQ, hR⟩
    rcases H.itemNodes_fwd hQ with hQ' | ⟨e, he, rfl⟩
    · exact ⟨Q, hQ', hR⟩
    · exact ⟨e.2.1, hOldN e he, (H.reach_node he hq).mp hR⟩
  · rintro ⟨Q, hQ, hR⟩
    rcases H.itemNodes_bwd hQ with hQ' | ⟨e, he, rfl⟩
    · exact ⟨Q, hQ', hR⟩
    · exact ⟨e.2.2.2, hNew e he, (H.reach_node he hq).mpr hR⟩

/-! ### The swap -/

theorem swapSpot : Record.SwapSpot Cat K r (r.renoded A es) (es.map Prod.fst) (rnOld r es) := by
  refine ⟨rn_same, by rw [rn_readoutItems', rn_readoutItems H.vt], fun κ hκ p d h => ?_,
    fun κ hκ p => ?_, fun κ hκ => H.lookup_not hκ, fun κ hκ => ?_, H.slots, H.shared⟩
  · rw [rn_readoutItems H.vt] at h; exact H.other_RO h hκ
  · rw [H.mem_CI, H.mem_CI']
    constructor
    · rintro (h | ⟨e, he, rfl, -⟩)
      · exact .inl h
      · exact absurd (List.mem_map.mpr ⟨e, he, rfl⟩) hκ
    · rintro (h | ⟨e, he, rfl, -⟩)
      · exact .inl h
      · exact absurd (List.mem_map.mpr ⟨e, he, rfl⟩) hκ
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hκ
    refine ⟨e.2.1, e.2.2.2, H.mem_CI.mpr (.inr ⟨e, he, rfl, rfl⟩), fun x hx => ?_,
      H.mem_CI'.mpr (.inr ⟨e, he, rfl, rfl⟩), fun x hx => ?_, H.itemLen_node he,
      fun q hq c hc kd => H.portOccs_node he hq hc kd⟩
    · rcases H.mem_CI.mp hx with h | ⟨e', he', hk, rfl⟩
      · exact absurd hκ (H.other_KN h)
      · rw [H.key_inj he' he hk]
    · rcases H.mem_CI'.mp hx with h | ⟨e', he', hk, rfl⟩
      · exact absurd hκ (H.other_KN h)
      · rw [H.key_inj he' he hk]

/-! ### The nodes written for the re-noding -/

theorem portOccs_low {Q q : ℕ} (hQ : Q < q) (hq : q < r.program.length) (b : Bool) :
    portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) (Cat.flatAddr r.program Q, b) = [] :=
  portOccs_of_lt _ ((H.flat r.program H.backward Q (by omega) q hq).2.2 hQ)

theorem sideOcc_new {e : ℕ × ℕ × Bool × ℕ} (he : e ∈ es) (hv : e.2.2.1 = false) {κ c : ℕ} {kd : ℕ × Bool}
    (h : Record.SideOcc Cat (r.renoded A es) e.2.2.2 κ c kd) :
    κ = e.1 ∧ ((c = 0 ∧ kd = (0, false)) ∨ (c = 1 ∧ kd = (0, true))) := by
  rcases H.node e he with ⟨hv', -⟩ | ⟨-, hlt, hl, hd⟩
  · rw [hv] at hv'; cases hv'
  have hn₀ := H.hi e he hv
  obtain ⟨h1, Q, h2, h3⟩ := h
  change kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program e.2.2.2)
    (Cat.flatAddr r.program Q, Record.sideDual (r.renoded A es) κ c) at h3
  have hlowQ : ∀ t ∈ rnOther r A, ∀ x ∈ t.crossingsKN, x = (κ, Q) →
      portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program e.2.2.2)
        (Cat.flatAddr r.program Q, Record.sideDual (r.renoded A es) κ c) = [] := by
    intro t ht x hx hxe
    have := (H.low t ht).1 x hx
    rw [hxe] at this
    exact H.portOccs_low (by omega) hl _
  rcases h2 with hc | ⟨d, hr⟩
  · rcases H.mem_CI'.mp hc with hO | ⟨e', he', rfl, rfl⟩
    · obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hO
      rw [hlowQ t ht _ hx rfl] at h3; cases h3
    · by_cases hee : e' = e
      · subst hee
        refine ⟨rfl, ?_⟩
        have hc2 : c < 2 := by
          rcases h1 with ⟨-, -, h⟩ | ⟨P', d, hr, -⟩
          · exact h
          · rw [rn_readoutItems'] at hr
            exact absurd (List.mem_map.mpr ⟨e', he', rfl⟩) (H.other_RO hr)
        obtain ⟨-, l2⟩ := H.lookup_mem he'
        obtain ⟨s0, s1⟩ := sideDual_of_lookup l2
        have hself := occ_self_dual H.flat H.backward hl hlt hd
        rcases c with _ | _ | c
        · rw [s0, Bool.not_true, hself] at h3
          exact .inl ⟨rfl, List.mem_singleton.mp h3⟩
        · rw [s1, portOccs_true_eq, hself] at h3
          refine .inr ⟨rfl, ?_⟩
          simpa using h3
        · omega
      · exfalso
        have hne : e'.2.2.2 ≠ e.2.2.2 := by
          intro hm
          rcases H.node e' he' with ⟨-, hm'⟩ | ⟨hv'', -⟩
          · have := H.lo e' he'; omega
          · exact hee (H.minj e' he' e he hv'' hv hm)
        rcases H.node e' he' with ⟨-, hm'⟩ | ⟨-, hlt', hl', hd'⟩
        · rw [hm', H.portOccs_low (Q := e'.2.1) (by have := H.lo e' he'; omega) hl] at h3; cases h3
        · have hF := (H.flat r.program H.backward _ hl' _ hl).2.1 _ hd'
          rw [if_neg hne, List.nil_append, H.portOccs_low (Q := e'.2.1) (by have := H.lo e' he'; omega) hl] at hF
          cases hb : Record.sideDual (r.renoded A es) e'.1 c
          · rw [hb, hF] at h3; cases h3
          · rw [hb, portOccs_true_eq, hF] at h3; cases h3
  · rw [rn_readoutItems'] at hr
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hr
    have : Q < n₀ := (H.low t ht).2 _ hx
    rw [H.portOccs_low (Q := Q) (by omega) hl] at h3; cases h3

omit H in
theorem not_old {q : ℕ} (hq : q < r.program.length) (h : ¬ rnOld r es q) :
    ∃ e ∈ es, e.2.2.1 = false ∧ q = e.2.2.2 := by
  by_contra hne
  exact h ⟨hq, fun e he hv hqe => hne ⟨e, he, hv, hqe⟩⟩

end RenodeSpot

/-- **Re-noding fresh crossings by the inverse passage keeps the runs of the diagram**: the record `r` whose vertex
trees end in the fresh crossings of `es` (key, node, flag, new node), to the record with them re-noded, given that
the contents do not use the nodes from `n₀` on. -/
theorem Record.renoded_runLink (H : RenodeSpot Cat r A es n₀)
    (habs : ∀ q, n₀ ≤ q → q < r.program.length → ∀ f < r.faces.length, ∀ X,
      ¬ OccAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r f)) (Cat.flatAddr r.program q) X) :
    Record.RunLink Cat K r (r.renoded A es) := by
  have HS := H.swapSpot (K := K)
  have hfresh : ∀ q < (r.renoded A es).program.length, ¬ rnOld r es q →
      (∀ p x y, Record.WOcc Cat K (r.renoded A es) q p x → Record.WOcc Cat K (r.renoded A es) q p y →
        Record.WLinked Cat K (r.renoded A es) x y) ∧
      ∀ B B', Record.WBlockAt Cat K (r.renoded A es) q B → Record.WBlockAt Cat K (r.renoded A es) q B' →
        Record.WChainLinked Cat K (r.renoded A es) q B B' := by
    intro q hq ho
    obtain ⟨e, he, hv, rfl⟩ := RenodeSpot.not_old hq ho
    refine Record.freshNode_runs (κ := e.1) (H.mem_CI'.mpr (.inr ⟨e, he, rfl, rfl⟩))
      (fun κ c kd h => H.sideOcc_new he hv h) (fun f X hX => ?_)
    obtain ⟨hf, hX⟩ := hX
    rw [HS.tag] at hX
    exact habs _ (H.hi e he hv) hq f (by rw [← HS.same.faces]; exact hf) X hX
  refine Record.RunLink.iso (HS.runIso ?_ (fun q hq ho => (hfresh q hq ho).1) (fun q hq ho => (hfresh q hq ho).2))
  rintro q ho ⟨c, o, hl⟩
  change r.program.getD q .empty = _ at hl
  by_cases hq : q < r.program.length
  · obtain ⟨e, he, hv, rfl⟩ := RenodeSpot.not_old hq ho
    rcases H.node e he with ⟨hv', -⟩ | ⟨-, -, -, hd⟩
    · rw [hv] at hv'; cases hv'
    · rw [hd] at hl; cases hl
  · rw [List.getD_eq_default _ _ (by omega)] at hl; cases hl

end Renode

end SymPlGH.Paper.Section14Record
