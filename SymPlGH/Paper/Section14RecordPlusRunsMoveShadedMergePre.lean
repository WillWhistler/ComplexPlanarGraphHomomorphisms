module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeFinal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivKeyed
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedTrack
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCoverNodes

/-!
# The record before the juxtaposition: its crossings, its passages and its two faces (proof of Lemma 14.23)

The facts of the record before the juxtaposition (`Record.sbPreMerge`) that the merge of the shaded bigon uses
(`Record.sbMerge_pre`):

* every crossing has a passage (`Record.lookup_of_crossing`); no key is that of a crossing and of a readout leaf
  (`Record.sbPreMerge_disj`): the trees of the re-rooting carry the crossings and readout leaves of the record before
  the move under the re-rooted keys (`Record.RerootItems`), the new crossings of the grafts have keys from `2b` on;
* the passage of each removed crossing is its passage in the merged reading (`Record.sbPreMerge_stub_inv`): the
  re-rooting inverts the passages of the crossings on the two paths, the new crossings have the inverse passage;
* the two faces across the bigon read items with distinct keys and sides, each side at one interval of slots, and
  their expansions with markers cover their targets;
* the keys of the removed crossings are read only in the two faces across the bigon (`Record.sbPreMerge_goneFace`):
  both sides of each lie in the merged reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Lists -/

theorem lookup_cons_ne_sb {a k : ℕ} {v : Bool} (l : List (ℕ × Bool)) (h : a ≠ k) :
    ((k, v) :: l).lookup a = l.lookup a := by
  have hb : (a == k) = false := beq_false_of_ne h
  simp only [List.lookup, hb]

theorem lookup_cons_self_sb {a : ℕ} {v : Bool} (l : List (ℕ × Bool)) : ((a, v) :: l).lookup a = some v := by
  simp [List.lookup]

theorem lookup_some_of_mem_sb : ∀ (l : List (ℕ × Bool)) {a : ℕ} {b : Bool}, (a, b) ∈ l → ∃ v, l.lookup a = some v
  | [], _, _, h => by simp at h
  | (k, v) :: l, a, b, h => by
    by_cases hk : a = k
    · subst hk; exact ⟨v, lookup_cons_self_sb l⟩
    · rcases List.mem_cons.mp h with h | h
      · simp at h; exact absurd h.1 hk
      · obtain ⟨w, hw⟩ := lookup_some_of_mem_sb l h
        exact ⟨w, by rw [lookup_cons_ne_sb l hk, hw]⟩

theorem lookup_append_none_sb : ∀ (A B : List (ℕ × Bool)) (a : ℕ), (∀ x ∈ A, x.1 ≠ a) →
    (A ++ B).lookup a = B.lookup a
  | [], _, _, _ => rfl
  | (k, v) :: A, B, a, h => by
    have hk : a ≠ k := fun e => h (k, v) List.mem_cons_self e.symm
    rw [List.cons_append, lookup_cons_ne_sb _ hk]
    exact lookup_append_none_sb A B a fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem lookup_skip_mid_sb : ∀ (A M B : List (ℕ × Bool)) (a : ℕ), (∀ x ∈ M, x.1 ≠ a) →
    (A ++ (M ++ B)).lookup a = (A ++ B).lookup a
  | [], M, B, a, h => lookup_append_none_sb M B a h
  | (k, v) :: A, M, B, a, h => by
    by_cases hk : a = k
    · subst hk; rw [List.cons_append, List.cons_append, lookup_cons_self_sb, lookup_cons_self_sb]
    · rw [List.cons_append, List.cons_append, lookup_cons_ne_sb _ hk, lookup_cons_ne_sb _ hk]
      exact lookup_skip_mid_sb A M B a h

theorem lookup_append_some_sb : ∀ (A B : List (ℕ × Bool)) {a : ℕ} {v : Bool}, A.lookup a = some v →
    (A ++ B).lookup a = some v
  | [], _, _, _, h => by simp [List.lookup] at h
  | (k, w) :: A, B, a, v, h => by
    by_cases hk : a = k
    · subst hk; rw [lookup_cons_self_sb] at h; rw [List.cons_append, lookup_cons_self_sb, h]
    · rw [lookup_cons_ne_sb _ hk] at h
      rw [List.cons_append, lookup_cons_ne_sb _ hk]
      exact lookup_append_some_sb A B h

theorem lookup_all_true_sb : ∀ (A : List (ℕ × Bool)) {a : ℕ}, (∀ x ∈ A, x.2 = true) → (∃ b, (a, b) ∈ A) →
    A.lookup a = some true
  | [], _, _, ⟨b, hb⟩ => by simp at hb
  | (k, w) :: A, a, h, ⟨b, hb⟩ => by
    by_cases hk : a = k
    · subst hk
      have := h (a, w) List.mem_cons_self
      simp only at this; subst this; exact lookup_cons_self_sb A
    · rw [lookup_cons_ne_sb _ hk]
      rcases List.mem_cons.mp hb with e | hb
      · simp at e; exact absurd e.1 hk
      · exact lookup_all_true_sb A (fun x hx => h x (List.mem_cons_of_mem _ hx)) ⟨b, hb⟩

/-- Two places of a list whose images under `G` concatenate to a list without repeats. -/
theorem flatMap_two_nodup_sb {α β : Type} {l : List α} {G : α → List β} (hnd : (l.flatMap G).Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) : (G l[i] ++ G l[j]).Nodup := by
  obtain ⟨h₁, h₂⟩ := List.nodup_flatMap.mp hnd
  refine List.nodup_append.mpr ⟨h₁ _ (List.getElem_mem hi), h₁ _ (List.getElem_mem hj), ?_⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · intro a ha b hb e; subst e
    exact (List.pairwise_iff_getElem.mp h₂ i j hi hj h) ha hb
  · intro a ha b hb e; subst e
    exact (List.pairwise_iff_getElem.mp h₂ j i hj hi h) hb ha

theorem mem_itemSlots_sb (r : Record) {l : List RItem} {j κ c k : ℕ}
    (h : (Record.itemSlots Cat r l)[j]? = some (κ, c, k)) : ∃ it ∈ l, it.key = κ ∧ it.sideCode = c := by
  have hm := List.mem_of_getElem? h
  unfold Record.itemSlots at hm
  obtain ⟨it, hit, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨k', -, e⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at e
  exact ⟨it, hit, e.1, e.2.1⟩

theorem relabel_key_rerootKey (B : ℕ) (N : List ℕ) (it : RItem) : (relabel B N it).key = rerootKey B N it.key := by
  unfold relabel rerootKey; split <;> rfl

theorem relabel_side_none_of {B : ℕ} {N : List ℕ} {it : RItem} (h : (relabel B N it).side = none) : it.side = none := by
  unfold relabel at h; split at h
  · simpa using h
  · exact h

theorem sbStretchCross_keys : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    keys.length = nodes.length → ∀ e ∈ sbStretchCross fs keys nodes, ∃ κ ∈ keys, ∃ p,
      e = (0, .crossing κ p true (.equality .nil))
  | [], _, _, _, e, he => by simp [sbStretchCross] at he
  | f :: fs, keys, nodes, hl, e, he => by
    by_cases h : f.1 = true
    · have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys nodes := by simp [sbStretchCross, h]
      rw [e'] at he; exact sbStretchCross_keys fs keys nodes hl e he
    · have hf : f.1 = false := by simpa using h
      have hl' : keys.tail.length = nodes.tail.length := by simp [hl]
      cases hn : nodes.headD none with
      | none =>
        have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e'] at he
        obtain ⟨κ, hκ, p, rfl⟩ := sbStretchCross_keys fs keys.tail nodes.tail hl' e he
        exact ⟨κ, List.mem_of_mem_tail hκ, p, rfl⟩
      | some p =>
        have e' : sbStretchCross (f :: fs) keys nodes =
            (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e'] at he
        rcases List.mem_cons.mp he with rfl | he
        · refine ⟨keys.headD 0, ?_, p, rfl⟩
          cases nodes with
          | nil => simp at hn
          | cons a l =>
            cases keys with
            | nil => simp at hl
            | cons k ks => simp
        · obtain ⟨κ, hκ, q, rfl⟩ := sbStretchCross_keys fs keys.tail nodes.tail hl' e he
          exact ⟨κ, List.mem_of_mem_tail hκ, q, rfl⟩

namespace Record

/-- **Every crossing has a passage.** -/
theorem lookup_of_crossing (s : Record) {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems s) :
    ∃ v, (Record.crossingInvs s).lookup κ = some v := by
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp h
  have hk : κ ∈ t.crossingsKI.map Prod.fst := by
    rw [← RTree.keys_crossings]; exact List.mem_map.mpr ⟨_, hct, rfl⟩
  obtain ⟨⟨κ', v⟩, hv, e⟩ := List.mem_map.mp hk
  simp only at e; subst e
  exact lookup_some_of_mem_sb _ (List.mem_flatMap.mpr ⟨t, ht, hv⟩)

variable (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)

theorem sbPreMerge_crossingItems :
    Record.crossingItems (r.sbPreMerge d ops) = (r.sbRrTrees d).flatMap (fun v => v.2.crossingsKN) ++
      (r.sbNewCross d).flatMap (fun v => v.2.crossingsKN) ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKN := by
  unfold Record.crossingItems; rw [sbPreMerge_trees]; simp [List.flatMap_append, List.flatMap_map]

theorem sbPreMerge_crossingInvs :
    Record.crossingInvs (r.sbPreMerge d ops) = (r.sbRrTrees d).flatMap (fun v => v.2.crossingsKI) ++
      (r.sbNewCross d).flatMap (fun v => v.2.crossingsKI) ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI := by
  unfold Record.crossingInvs; rw [sbPreMerge_trees]; simp [List.flatMap_append, List.flatMap_map]

theorem sbRr_crossingItems :
    Record.crossingItems (r.sbRr d ops) = (r.sbRrTrees d).flatMap (fun v => v.2.crossingsKN) ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKN := by
  have ht : (r.sbRr d ops).trees = (r.sbRrTrees d).map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd := rfl
  unfold Record.crossingItems; rw [ht]; simp [List.flatMap_append, List.flatMap_map]

theorem sbRr_crossingInvs :
    Record.crossingInvs (r.sbRr d ops) = (r.sbRrTrees d).flatMap (fun v => v.2.crossingsKI) ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI := by
  have ht : (r.sbRr d ops).trees = (r.sbRrTrees d).map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd := rfl
  unfold Record.crossingInvs; rw [ht]; simp [List.flatMap_append, List.flatMap_map]

/-- The new crossings: keys from `2b` on, the inverse passage. -/
theorem sbNewCross_facts :
    (∀ c ∈ (r.sbNewCross d).flatMap (fun v => v.2.crossingsKN), 2 * r.sbKeyBound ≤ c.1) ∧
    (∀ c ∈ (r.sbNewCross d).flatMap (fun v => v.2.crossingsKI), 2 * r.sbKeyBound ≤ c.1 ∧ c.2 = true) ∧
    (∀ v ∈ r.sbNewCross d, v.2.readoutsKND = []) := by
  have hL : (r.sbLeftKeys d).length = (r.sbParts d).sL.1.length := by simp [Record.sbLeftKeys]
  have hLk : ∀ κ ∈ r.sbLeftKeys d, 2 * r.sbKeyBound ≤ κ := by
    intro κ hκ; unfold Record.sbLeftKeys at hκ
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hκ; omega
  have gen : ∀ v ∈ r.sbNewCross d, ∃ κ P, 2 * r.sbKeyBound ≤ κ ∧ v = (0, .crossing κ P true (.equality .nil)) := by
    intro v hv
    unfold sbNewCross at hv
    rcases List.mem_append.mp hv with hv | hv
    · cases hs : (r.sbParts d).sI.1 with
      | none => rw [hs] at hv; simp at hv
      | some P => rw [hs] at hv; simp only [List.mem_singleton] at hv; exact ⟨_, P, le_rfl, hv⟩
    · obtain ⟨κ, hκ, P, rfl⟩ := sbStretchCross_keys _ _ _ hL v hv
      exact ⟨κ, P, hLk κ hκ, rfl⟩
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.mp hc
    obtain ⟨κ, P, hκ, rfl⟩ := gen v hv
    simp [RTree.crossingsKN, RForest.crossingsKN] at hcv; subst hcv; exact hκ
  · obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.mp hc
    obtain ⟨κ, P, hκ, rfl⟩ := gen v hv
    simp [RTree.crossingsKI, RForest.crossingsKI] at hcv; subst hcv; exact ⟨hκ, rfl⟩
  · obtain ⟨κ, P, -, rfl⟩ := gen v hv
    simp [RTree.readoutsKND, RForest.readoutsKND]

theorem sbPreMerge_readouts {x : ℕ × ℕ × ℕ} (hx : x ∈ Record.readoutItems (r.sbPreMerge d ops)) :
    x ∈ Record.readoutItems (r.sbRr d ops) := by
  unfold Record.readoutItems at hx ⊢
  rw [sbPreMerge_trees] at hx
  have ht : (r.sbRr d ops).trees = (r.sbRrTrees d).map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd := rfl
  rw [ht]
  simp only [List.map_append, List.flatMap_append, List.mem_append] at hx ⊢
  rcases hx with (hx | hx) | hx
  · exact .inl hx
  · exfalso
    obtain ⟨t, ht', hxt⟩ := List.mem_flatMap.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht'
    rw [(sbNewCross_facts r d).2.2 v hv] at hxt
    simp at hxt
  · exact .inr hx

theorem sbRr_readouts_sub {x : ℕ × ℕ × ℕ} (hx : x ∈ Record.readoutItems (r.sbRr d ops)) :
    x ∈ Record.readoutItems (r.sbPreMerge d ops) := by
  unfold Record.readoutItems at hx ⊢
  rw [sbPreMerge_trees]
  have ht : (r.sbRr d ops).trees = (r.sbRrTrees d).map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd := rfl
  rw [ht] at hx
  simp only [List.map_append, List.flatMap_append, List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · exact .inl (.inl hx)
  · exact .inr hx

variable {r d}

/-- The keys of the crossings and readout leaves of the re-rooted record lie below `2b`. -/
theorem sbRr_keys_lt (hI : RunInv K r) (h : SBShape r d) :
    (∀ x ∈ Record.crossingItems (r.sbRr d ops), x.1 < 2 * r.sbKeyBound) ∧
    (∀ x ∈ Record.readoutItems (r.sbRr d ops), x.1 < 2 * r.sbKeyBound) := by
  have rI := Record.sbRr_rerootItems hI h ops
  have lt : ∀ y, y < r.sbKeyBound → rerootKey r.sbKeyBound (r.sbRrKeys d) y < 2 * r.sbKeyBound := by
    intro y hy; unfold rerootKey; split <;> omega
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (rI.crossings _).mp hx
    exact lt _ (rI.crossKeys y hy)
  · obtain ⟨y, hy, rfl⟩ := (rI.readouts _).mp hx
    exact lt _ (rI.readKeys y hy)

theorem sbRr_cross_read (hI : RunInv K r) (h : SBShape r d) {κ p p' d' : ℕ}
    (hc : (κ, p) ∈ Record.crossingItems (r.sbRr d ops)) (hr : (κ, p', d') ∈ Record.readoutItems (r.sbRr d ops)) :
    False := by
  have rI := Record.sbRr_rerootItems hI h ops
  obtain ⟨y, hy, ey⟩ := (rI.crossings _).mp hc
  obtain ⟨z, hz, ez⟩ := (rI.readouts _).mp hr
  simp only [Prod.mk.injEq] at ey ez
  have e := rerootKey_inj (rI.crossKeys y hy) (rI.readKeys z hz) (ey.1.symm.trans ez.1)
  have hk : ((r.sbR d ops).trees.flatMap RTree.keys).Nodup := hI.keysNodup
  exact cross_read_disjoint hk (κ := y.1) (p := y.2) (p' := z.2.1) (d := z.2.2) hy (by rw [e]; exact hz)

/-- **No key is that of a crossing and of a readout leaf** in the record before the juxtaposition. -/
theorem sbPreMerge_disj (hI : RunInv K r) (h : SBShape r d) :
    ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (r.sbPreMerge d ops) →
      (κ, p', d') ∈ Record.readoutItems (r.sbPreMerge d ops) → False := by
  intro κ p p' d' hc hr
  have hr' := sbPreMerge_readouts r d ops hr
  obtain ⟨-, rdK⟩ := sbRr_keys_lt (r := r) (d := d) ops hI h
  rw [sbPreMerge_crossingItems] at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · exact sbRr_cross_read ops hI h (by rw [sbRr_crossingItems]; exact List.mem_append_left _ hc) hr'
    · have h₁ := (sbNewCross_facts r d).1 _ hc
      have h₂ := rdK _ hr'
      simp only at h₁ h₂; omega
  · exact sbRr_cross_read ops hI h (by rw [sbRr_crossingItems]; exact List.mem_append_right _ hc) hr'

/-- **The passage of a removed crossing** in the record before the juxtaposition. -/
theorem sbPreMerge_stub_inv (hI : RunInv K r) (h : SBShape r d) :
    ∀ e ∈ NormStep.stubs (r.sbParts d).steps, (Record.crossingInvs (r.sbPreMerge d ops)).lookup e.1 = some e.2.2 := by
  intro e he
  rw [← Record.sb_stub_inv hI d e he]
  have hc := Record.sb_stub_cross h ops e he
  obtain ⟨crK, -⟩ := sbRr_keys_lt (r := r) (d := d) ops hI h
  obtain ⟨ncK, ncI, -⟩ := sbNewCross_facts r d
  have rrKI : ∀ x ∈ Record.crossingInvs (r.sbRr d ops), x.1 < 2 * r.sbKeyBound := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have hk : x.1 ∈ t.crossingsKN.map Prod.fst := by rw [RTree.keys_crossings]; exact List.mem_map.mpr ⟨x, hxt, rfl⟩
    obtain ⟨y, hy, ey⟩ := List.mem_map.mp hk
    rw [← ey]; exact crK y (List.mem_flatMap.mpr ⟨t, ht, hy⟩)
  have hrr : ∀ x ∈ (r.sbRrTrees d).flatMap (fun v => v.2.crossingsKI), x.1 < 2 * r.sbKeyBound := fun x hx =>
    rrKI x (by rw [sbRr_crossingInvs]; exact List.mem_append_left _ hx)
  rw [sbPreMerge_crossingInvs, List.append_assoc]
  rw [sbPreMerge_crossingItems] at hc
  by_cases hlt : e.1 < 2 * r.sbKeyBound
  · -- an old crossing, re-keyed
    have hc' : (e.1, e.2.1) ∈ Record.crossingItems (r.sbRr d ops) := by
      rw [sbRr_crossingItems]
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact List.mem_append_left _ hc
        · have := ncK _ hc; simp only at this; omega
      · exact List.mem_append_right _ hc
    rw [lookup_skip_mid_sb _ _ _ _ (fun x hx => by have := (ncI x hx).1; omega), ← sbRr_crossingInvs r d ops]
    have rI := Record.sbRr_rerootItems hI h ops
    obtain ⟨y, hy, ey⟩ := (rI.crossings _).mp hc'
    simp only [Prod.mk.injEq] at ey
    have hyB := rI.crossKeys y hy
    rw [ey.1, rI.invs y.1 hyB]
    obtain ⟨v, hv⟩ := lookup_of_crossing (r.sbR d ops) (κ := y.1) (p := y.2) hy
    have hpass : r.passOf y.1 = v := by
      rw [Record.passOf_eq_lookup]
      have : (Record.crossingInvs r).lookup y.1 = some v := hv
      rw [this]; rfl
    rw [hv]
    unfold rerootKey Record.sbInv
    split
    · simp only [Option.map_some, Option.some.injEq]
      rw [if_neg (by omega), if_pos (by omega), show r.sbKeyBound + y.1 - r.sbKeyBound = y.1 by omega, hpass]
    · simp only [Option.map_some, Option.some.injEq]
      first | exact hpass.symm | rw [if_pos hyB, hpass]
  · -- a new crossing
    have hin : ∃ b, (e.1, b) ∈ (r.sbNewCross d).flatMap (fun v => v.2.crossingsKI) := by
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exfalso
          have : (e.1, e.2.1) ∈ Record.crossingItems (r.sbRr d ops) := by
            rw [sbRr_crossingItems]; exact List.mem_append_left _ hc
          exact hlt (crK _ this)
        · obtain ⟨v, hv, hcv⟩ := List.mem_flatMap.mp hc
          have hk : e.1 ∈ v.2.crossingsKI.map Prod.fst := by
            rw [← RTree.keys_crossings]; exact List.mem_map.mpr ⟨_, hcv, rfl⟩
          obtain ⟨⟨k, b⟩, hb, ek⟩ := List.mem_map.mp hk
          simp only at ek; subst ek
          exact ⟨b, List.mem_flatMap.mpr ⟨v, hv, hb⟩⟩
      · exfalso
        have : (e.1, e.2.1) ∈ Record.crossingItems (r.sbRr d ops) := by
          rw [sbRr_crossingItems]; exact List.mem_append_right _ hc
        exact hlt (crK _ this)
    rw [lookup_append_none_sb _ _ _ (fun x hx => by have := hrr x hx; omega)]
    have hs : r.sbInv e.1 = true := by unfold Record.sbInv; rw [if_neg (by omega), if_neg (by omega)]
    rw [hs]
    exact lookup_append_some_sb _ _ (lookup_all_true_sb _ (fun x hx => (ncI x hx).2) hin)

/-! ## The faces -/

theorem faceReading_vac_perm (f : List ℕ × List (List RItem) × ℕ) :
    ((Record.faceReading f).map RItem.vacPair).Perm (f.2.1.flatten.map RItem.vacPair) :=
  ((List.reverse_perm _).flatten).map _

/-- The items of two faces of a record whose items have distinct keys and sides. -/
theorem two_faces_nodup {s : Record} (hk : (s.allItems.map RItem.vacPair).Nodup) {i j : ℕ}
    (hi : i < s.faces.length) (hj : j < s.faces.length) (hij : i ≠ j) :
    ((Record.faceReading (s.faces.getD i ([], [], 0)) ++ Record.faceReading (s.faces.getD j ([], [], 0))).map
      RItem.vacPair).Nodup := by
  rw [allItems_pairs_eq] at hk
  have h := flatMap_two_nodup_sb hk hi hj hij
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, List.map_append]
  exact ((faceReading_vac_perm _).append (faceReading_vac_perm _)).nodup_iff.mpr h

/-- **The keys of the removed crossings are read only in the two faces across the bigon.** -/
theorem sbPreMerge_goneFace (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    (hk : ((r.sbPreMerge d ops).allItems.map RItem.vacPair).Nodup) :
    ∀ f < (r.sbPreMerge d ops).faces.length, ∀ j κ c k : ℕ, κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst →
      (Record.readingSlots Cat (r.sbPreMerge d ops) f)[j]? = some (κ, c, k) → f = r.sbI₂ d ∨ f = r.sbI₁ d := by
  intro f hf j κ c k hκ hs
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hf₂, hf₁⟩ := hne
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hκ
  rw [readingSlots_eq_itemSlots] at hs
  obtain ⟨it, hit, hkey, -⟩ := mem_itemSlots_sb (Cat := Cat) _ hs
  have hXl : (r.sbPreMerge d ops).faces.length = r.faces.length := by
    show (((r.sbRrE d ops).faces.set (r.sbI₁ d) _).set (r.sbI₂ d) _).length = _
    rw [List.length_set, List.length_set, hlen]
  have hfr : f < r.faces.length := by omega
  have hface : (r.sbPreMerge d ops).faces.getD f ([], [], 0) = (r.sbRrE d ops).faces.getD f ([], [], 0) := by
    show (((r.sbRrE d ops).faces.set (r.sbI₁ d) _).set (r.sbI₂ d) _).getD f _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf₂), List.getElem?_set_ne (Ne.symm hf₁),
      ← List.getD_eq_getElem?_getD]
  rw [hface, sbRrE_faces, List.getD_eq_getElem _ _ (by simpa using hfr), List.getElem_map] at hit
  unfold Record.faceReading at hit
  obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hit
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
  obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hil
  have hall : it₀ ∈ r.allItems :=
    List.mem_flatMap.mpr ⟨r.faces[f], List.getElem_mem hfr, List.mem_flatten.mpr ⟨l₀, hl₀, hit₀⟩⟩
  have hcross := Record.sb_stub_cross h ops e he
  cases hsd : (relabel r.sbKeyBound (r.sbRrKeys d) it₀).side with
  | none =>
    have h₀ := relabel_side_none_of hsd
    have hrk := (hI.keyed.2 it₀ hall).2 h₀
    unfold Record.readoutKeys at hrk
    obtain ⟨t, ht, hkt⟩ := List.mem_flatMap.mp hrk
    rw [← RTree.readoutKeys_map] at hkt
    obtain ⟨z, hz, ez⟩ := List.mem_map.mp hkt
    have hzr : z ∈ Record.readoutItems (r.sbR d ops) := List.mem_flatMap.mpr ⟨t, ht, hz⟩
    have rI := Record.sbRr_rerootItems hI h ops
    have hz' := (rI.readouts _).mpr ⟨z, hzr, rfl⟩
    have hzX := sbRr_readouts_sub r d ops hz'
    rw [relabel_key_rerootKey] at hkey
    rw [ez, hkey] at hzX
    exact sbPreMerge_disj ops hI h _ _ _ _ hcross hzX
  | some c' =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨A, B, C, hR, -, -⟩ := hblk i hi
    set x : RItem := if c' then farI (NormStep.stubs (r.sbParts d).steps)[i]
      else nearI (NormStep.stubs (r.sbParts d).steps)[i] with hx
    have hxR : x ∈ r.sbReading₀ d := by
      rw [hR]; cases c' <;> simp [hx]
    have hxv : x.vacPair = (relabel r.sbKeyBound (r.sbRrKeys d) it₀).vacPair := by
      unfold RItem.vacPair; rw [hkey, hsd]; cases c' <;> simp [hx, nearI, farI]
    rw [← Record.sbMergedRot_eq hI d h hFS] at hxR
    obtain ⟨c₂, c₁, rd₂, rd₁⟩ := Record.sbPreMerge_content r d ops hFS.i₁_lt hFS.i₂_lt hFS.ne hlen
    have hin : x ∈ Record.faceReading ((r.sbPreMerge d ops).faces.getD (r.sbI₂ d) ([], [], 0)) ∨
        x ∈ Record.faceReading ((r.sbPreMerge d ops).faces.getD (r.sbI₁ d) ([], [], 0)) := by
      rw [rd₂, rd₁, sbRead₂_split]
      unfold sbMergedRot at hxR
      simp only [List.mem_append] at hxR ⊢
      rcases hxR with (h' | h') | h'
      · exact .inl (.inr h')
      · exact .inr h'
      · exact .inl (.inl h')
    have hmemf : relabel r.sbKeyBound (r.sbRrKeys d) it₀ ∈
        Record.faceReading ((r.sbPreMerge d ops).faces.getD f ([], [], 0)) := by
      rw [hface, sbRrE_faces, List.getD_eq_getElem _ _ (by simpa using hfr), List.getElem_map]
      unfold Record.faceReading
      exact List.mem_flatten.mpr ⟨_, List.mem_reverse.mpr (List.mem_map_of_mem hl₀), List.mem_map_of_mem hit₀⟩
    have hi₁ : r.sbI₁ d < (r.sbPreMerge d ops).faces.length := by rw [hXl]; exact hFS.i₁_lt
    have hi₂ : r.sbI₂ d < (r.sbPreMerge d ops).faces.length := by rw [hXl]; exact hFS.i₂_lt
    rcases hin with hin | hin
    · have hnd := two_faces_nodup hk hf hi₂ hf₂
      rw [List.map_append] at hnd
      exact List.disjoint_of_nodup_append hnd (List.mem_map_of_mem hmemf) (by rw [← hxv]; exact List.mem_map_of_mem hin)
    · have hnd := two_faces_nodup hk hf hi₁ hf₁
      rw [List.map_append] at hnd
      exact List.disjoint_of_nodup_append hnd (List.mem_map_of_mem hmemf) (by rw [← hxv]; exact List.mem_map_of_mem hin)

end Record

end SymPlGH.Paper.Section14Record
