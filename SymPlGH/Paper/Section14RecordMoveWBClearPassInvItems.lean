module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvRecTrees

/-!
# The items of the readings after the pass of a deleted corner (proof of Theorem 14.10, `Clearing`, on records)

After the pass at `k`, the entry of the dart `a = R (L k)` has lost the items of the moved stretch at its start, the
entry of `k` reads them after the items of its stretch (with the far side of a new crossing), the entry of
`b = L (L k)` ends with the near side of a new crossing, and every side of the crossing of the pass reads its new node
(`passE_a`, `passE_k`, `passE_b`, `passE_other`). So the items of the readings after the pass are those before, the
sides of the crossing of the pass reading its new node, and the two sides of a new crossing (`passRec_allItems_perm`).

The record after the pass keeps the items keyed (`passRec_itemsKeyed`), every item of a reading an item of a tree
(`passRec_itemsOfTrees`), the entries starting with the items of the stretches (`passRec_entriesStart`), the faces
and the stretches keyed (`passRec_facesNodup`, `passRec_stretchesKeyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-! ## Lists of entries -/

theorem zip_map_self {β : Type} (g : ℕ → β) : ∀ l : List ℕ, l.zip (l.map g) = l.map fun i => (i, g i)
  | [] => rfl
  | i :: l => by simp [zip_map_self g l]

/-- **The entries of a face, dart by dart.** -/
theorem map_faceItems {f : List ℕ × List (List RItem) × ℕ} (hl : f.2.1.length = f.1.length) (hn : f.1.Nodup) :
    f.1.map (faceItems f) = f.2.1 := by
  apply List.ext_getElem (by simp [hl])
  intro j h₁ h₂
  simp only [List.getElem_map, faceItems]
  rw [hn.idxOf_getElem j (by simpa using h₁), List.getD_eq_getElem _ _ h₂]

theorem mem_zip_faceItems {f : List ℕ × List (List RItem) × ℕ} (hl : f.2.1.length = f.1.length) (hn : f.1.Nodup)
    {i : ℕ} (hi : i ∈ f.1) : (i, faceItems f i) ∈ f.1.zip f.2.1 := by
  rw [← map_faceItems hl hn, zip_map_self]
  exact List.mem_map_of_mem hi

/-- Joined lists that agree, dart by dart, up to added parts. -/
theorem flatMap_perm_add {α β : Type} (E O P Q : α → List β) :
    ∀ l : List α, (∀ i ∈ l, (E i ++ P i).Perm (O i ++ Q i)) →
      (l.flatMap E ++ l.flatMap P).Perm (l.flatMap O ++ l.flatMap Q)
  | [], _ => by simp
  | i :: l, h => by
    have hi := h i List.mem_cons_self
    have ih := flatMap_perm_add E O P Q l fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [List.flatMap_cons]
    have e₁ : (E i ++ l.flatMap E ++ (P i ++ l.flatMap P)).Perm ((E i ++ P i) ++ (l.flatMap E ++ l.flatMap P)) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm.trans (by
        simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm))
    have e₂ : (O i ++ l.flatMap O ++ (Q i ++ l.flatMap Q)).Perm ((O i ++ Q i) ++ (l.flatMap O ++ l.flatMap Q)) := by
      simp only [List.append_assoc]
      exact List.Perm.append_left _ (List.perm_append_comm.trans (by
        simp only [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm))
    exact e₁.trans ((hi.append ih).trans e₂.symm)

theorem flatMap_indicator {β : Type} (x : ℕ) (X : List β) :
    ∀ l : List ℕ, (l.flatMap fun i => if i = x then X else []) = (List.replicate (l.count x) X).flatten
  | [] => rfl
  | i :: l => by
    rw [List.flatMap_cons, flatMap_indicator x X l, List.count_cons]
    by_cases h : i = x
    · subst h; simp [List.replicate_succ]
    · have : (i == x) = false := by simpa using h
      simp [h, this]

theorem flatMap_append_fun {α β : Type} (f g : α → List β) :
    ∀ l : List α, (l.flatMap fun i => f i ++ g i).Perm (l.flatMap f ++ l.flatMap g)
  | [] => by simp
  | i :: l => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ (flatMap_append_fun f g l)).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-! ## The entries after the pass -/

/-- The near side of the crossing of the pass. -/
def Record.passNear (r : Record) (k : ℕ) : RItem := ⟨r.passKey k, some false, r.passNode k⟩

/-- The far side of the crossing of the pass. -/
def Record.passFar (r : Record) (k : ℕ) : RItem := ⟨r.passKey k, some true, r.passNode k⟩

/-- The old entry of a dart with the sides of the crossing of the pass reading its new node. -/
def Record.passO (r : Record) (k : ℕ) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  (faceItems f i).map (passRel (r.passKey k) (r.passNode k))

theorem passE_other (f : List ℕ × List (List RItem) × ℕ) {i : ℕ} (hk : i ≠ k) (ha : i ≠ r.passA k)
    (hb : i ≠ r.passB k) : r.passE k f i = r.passO k f i := by
  unfold Record.passE passEntry
  simp only [hk, ha, hb, ite_false, and_false]
  rfl

theorem passE_a (f : List ℕ × List (List RItem) × ℕ) (hk : r.passA k ≠ k) (hb : r.passA k ≠ r.passB k) :
    r.passE k f (r.passA k) = (r.passO k f (r.passA k)).drop (r.passMoved k).length := by
  unfold Record.passE passEntry
  simp only [hk, hb, ite_false, and_false, ite_true]
  rfl

theorem passE_k (f : List ℕ × List (List RItem) × ℕ) (ha : k ≠ r.passA k) :
    r.passE k f k = (r.passO k f k).take (r.passNR k) ++ r.passMoved k ++
      (if r.passFresh k then [r.passFar k] else []) ++ (r.passO k f k).drop (r.passNR k) ++
      (if r.passFresh k ∧ k = r.passB k then [r.passNear k] else []) := by
  unfold Record.passE passEntry
  simp only [if_neg ha, ite_true]
  by_cases hb : r.passFresh k = true ∧ k = r.passB k
  · rw [if_pos hb, if_pos hb]; rfl
  · rw [if_neg hb, if_neg hb, List.append_nil]; rfl

theorem passE_b (f : List ℕ × List (List RItem) × ℕ) (hk : r.passB k ≠ k) (ha : r.passB k ≠ r.passA k) :
    r.passE k f (r.passB k) = r.passO k f (r.passB k) ++ (if r.passFresh k then [r.passNear k] else []) := by
  unfold Record.passE passEntry
  simp only [if_neg ha, if_neg hk, and_true]
  cases r.passFresh k
  · simp only [Bool.false_eq_true, ite_false, List.append_nil]; rfl
  · simp only [ite_true]; rfl

/-! ## Facts of the place of the pass -/

variable (hS : StageInv K letters r) (hs : PassSpot r k)

/-- The darts of a face are distinct. -/
theorem face_nodup (hS : StageInv K letters r) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) : f.1.Nodup :=
  (List.nodup_flatMap.mp hS.facesNodup.1).1 f hf

/-- A dart lies in at most one face. -/
theorem face_unique (hS : StageInv K letters r) {f g : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hg : g ∈ r.faces) {i : ℕ} (hif : i ∈ f.1) (hig : i ∈ g.1) : f = g :=
  eq_of_filter_length_le (filter_mem_length_le r.faces Prod.fst i hS.facesNodup.1) hf hg (by simpa using hif)
    (by simpa using hig)

theorem count_darts_one (hS : StageInv K letters r) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ}
    (hi : i ∈ f.1) : (r.faces.flatMap Prod.fst).count i = 1 :=
  List.count_eq_one_of_mem hS.facesNodup.1 (List.mem_flatMap.mpr ⟨f, hf, hi⟩)

include hS hs in
theorem passA_ne_b : r.passA k ≠ r.passB k := by
  obtain ⟨f, hf, pre, post, he⟩ := hs.face_a
  have hn := face_nodup hS hf
  rw [he] at hn
  intro e
  have := (List.nodup_append.mp hn).2.1
  rw [List.nodup_cons] at this
  exact this.1 (by rw [e]; exact List.mem_cons_self)

include hs in
theorem passR_a : r.graph.R (r.passA k) = r.graph.L k := (hs.R_inv _ hs.lk_lt).2

/-- The items of the stretch of the edge of `L k` are the moved items. -/
theorem stretchItems_lk : r.stretchItems (r.graph.L k) = r.passMoved k := rfl

include hS hs in
/-- **The keys of the hanging trees are not the key of the crossing of the pass.** -/
theorem passRel_stretchItems (j : ℕ) :
    (r.stretchItems j).map (passRel (r.passKey k) (r.passNode k)) = r.stretchItems j := by
  refine (List.map_congr_left (g := fun x => x) fun it hit => ?_).trans (List.map_id' _)
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
  have htr : t.2 ∈ r.stretchTrees := by
    cases hl : r.stretches.lookup j with
    | none => simp [hl] at ht
    | some l =>
      simp only [hl, Option.getD_some] at ht
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
      simp only [Record.stretchTrees, List.mem_flatMap, List.mem_map]
      exact ⟨(j, l), by rw [e]; simp, t, ht, rfl⟩
  exact passRel_of_key_ne fun e => passKey_not_stretch hS hs t.2 htr (e ▸ RTree.key_mem_ritems t.2 it hit)

include hS hs in
/-- The moved items do not read the crossing of the pass. -/
theorem passRel_moved : (r.passMoved k).map (passRel (r.passKey k) (r.passNode k)) = r.passMoved k :=
  passRel_stretchItems hS hs (r.graph.L k)

include hS in
/-- The entry of a dart of a face starts with the items of its stretch. -/
theorem stretch_prefix {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    r.stretchItems (r.graph.R i) <+: faceItems f i :=
  hS.entriesStart f hf _ (mem_zip_faceItems (hS.facesNodup.2.2 f hf) (face_nodup hS hf) hi)

include hS hs in
/-- **The old entry of `a` starts with the moved items.** -/
theorem passO_a {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (ha : r.passA k ∈ f.1) :
    r.passO k f (r.passA k) = r.passMoved k ++ (r.passO k f (r.passA k)).drop (r.passMoved k).length := by
  obtain ⟨t, ht⟩ := stretch_prefix hS hf ha
  rw [passR_a hs, stretchItems_lk] at ht
  unfold Record.passO
  rw [← ht, List.map_append, passRel_moved hS hs]
  simp

include hS hs in
/-- **The old entry of `k` starts with the items of the stretch of `R k`.** -/
theorem passO_k_take {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hk : k ∈ f.1) :
    (r.passO k f k).take (r.passNR k) = r.stretchItems (r.graph.R k) := by
  obtain ⟨t, ht⟩ := stretch_prefix hS hf hk
  unfold Record.passO Record.passNR
  rw [← ht, List.map_append, passRel_stretchItems hS hs]
  simp

/-! ## The items of the readings -/

include hS hs in
/-- **Every dart of a face after the pass**, against the old entry: the entry of `a` with the moved items is the old
entry, and the old entry of `k`, `b` with the added items is the new one. -/
theorem passE_perm {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    (r.passE k f i ++ (if i = r.passA k then r.passMoved k else [])).Perm
      (r.passO k f i ++ ((if i = k then r.passMoved k ++ (if r.passFresh k then [r.passFar k] else []) else []) ++
        (if r.passFresh k ∧ i = r.passB k then [r.passNear k] else []))) := by
  have hab := passA_ne_b hS hs
  have hak := hs.a_ne
  by_cases hia : i = r.passA k
  · subst hia
    rw [passE_a f hak hab]
    simp only [ite_true, hak, ite_false, hab, and_false, List.append_nil]
    conv_rhs => rw [passO_a hS hs hf hi]
    exact List.perm_append_comm
  · by_cases hik : i = k
    · subst i
      rw [passE_k f (Ne.symm hak)]
      simp only [hia, ite_false, ite_true, List.append_nil]
      have e : r.passO k f k = (r.passO k f k).take (r.passNR k) ++ (r.passO k f k).drop (r.passNR k) :=
        (List.take_append_drop _ _).symm
      conv_rhs => rw [e]
      simpa only [List.append_assoc] using List.Perm.append_left ((r.passO k f k).take (r.passNR k))
        ((List.perm_append_comm (l₁ := r.passMoved k ++ (if r.passFresh k then [r.passFar k] else []))
          (l₂ := (r.passO k f k).drop (r.passNR k))).append_right
            (if r.passFresh k ∧ k = r.passB k then [r.passNear k] else []))
    · by_cases hib : i = r.passB k
      · subst hib
        rw [passE_b f hik hia]
        simp [hia, hik]
      · rw [passE_other f hik hia hib]
        simp [hia, hik, hib]

include hS hs in
/-- **The items of the readings after the pass**: those before, the sides of the crossing of the pass reading its
new node, and the two sides of a new crossing. -/
theorem passRec_allItems_perm : (r.passRec k).allItems.Perm
    (r.allItems.map (passRel (r.passKey k) (r.passNode k)) ++
      if r.passFresh k then [r.passFar k, r.passNear k] else []) := by
  have h := hs.fz_ne
  obtain ⟨fk, hfk, hkf⟩ := hs.face_k
  obtain ⟨fa, hfa, pre, post, hea⟩ := hs.face_a
  have haf : r.passA k ∈ fa.1 := by rw [hea]; simp
  have hbf : r.passB k ∈ fa.1 := by rw [hea]; simp
  set D := r.faces.flatMap Prod.fst
  have e₁ : (r.passRec k).allItems = r.faces.flatMap fun f => f.1.flatMap (r.passE k f) := by
    rw [Record.allItems, passRec_faces h, List.flatMap_map]
    simp [List.flatMap_def]
  have e₂ : r.allItems.map (passRel (r.passKey k) (r.passNode k)) =
      r.faces.flatMap fun f => f.1.flatMap (r.passO k f) := by
    rw [Record.allItems, List.map_flatMap]
    refine List.flatMap_congr fun f hf => ?_
    rw [← map_faceItems (hS.facesNodup.2.2 f hf) (face_nodup hS hf), List.map_flatten, List.map_map]
    rfl
  have hassoc : ∀ g : ℕ → List RItem, (r.faces.flatMap fun f => f.1.flatMap g) = D.flatMap g := by
    intro g; simp [D, List.flatMap_assoc]
  have hP : ((r.faces.flatMap fun f => f.1.flatMap (r.passE k f)) ++
      D.flatMap (fun i => if i = r.passA k then r.passMoved k else [])).Perm
      ((r.faces.flatMap fun f => f.1.flatMap (r.passO k f)) ++
        D.flatMap fun i => (if i = k then r.passMoved k ++ (if r.passFresh k then [r.passFar k] else []) else []) ++
          (if r.passFresh k ∧ i = r.passB k then [r.passNear k] else [])) := by
    rw [← hassoc, ← hassoc]
    refine flatMap_perm_add _ _ _ _ r.faces fun f hf => ?_
    exact flatMap_perm_add _ _ _ _ f.1 fun i hi => passE_perm hS hs hf hi
  rw [flatMap_indicator, count_darts_one hS hfa haf] at hP
  have hQ := flatMap_append_fun (fun i => if i = k then r.passMoved k ++
    (if r.passFresh k then [r.passFar k] else []) else []) (fun i => if r.passFresh k ∧ i = r.passB k then
      [r.passNear k] else []) D
  rw [flatMap_indicator, count_darts_one hS hfk hkf] at hQ
  replace hP := hP.trans (hQ.append_left _)
  have hb : (D.flatMap fun i => if r.passFresh k ∧ i = r.passB k then [r.passNear k] else []) =
      if r.passFresh k then [r.passNear k] else [] := by
    split
    · next hf => simp only [hf, true_and]; rw [flatMap_indicator, count_darts_one hS hfa hbf]; simp
    · next hf => simp [hf]
  rw [hb] at hP
  simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil] at hP
  rw [e₁, e₂]
  refine (List.perm_append_right_iff (r.passMoved k)).mp (hP.trans ?_)
  simp only [List.append_assoc]
  refine List.Perm.append_left _ ?_
  cases r.passFresh k
  · simp
  · simp only [ite_true, List.append_assoc, List.singleton_append]
    exact List.perm_append_comm

/-! ## The invariants of the items -/

include hS hs in
/-- **The items after the pass are keyed.** -/
theorem passRec_itemsKeyed : (r.passRec k).ItemsKeyed := by
  have hA := passRec_allItems_perm hS hs
  obtain ⟨-, -, -, -, -, -, -, hfr, -, hk'⟩ := passWs_facts hS hs
  refine ⟨?_, fun it hit => ?_⟩
  · refine (hA.map _).nodup_iff.mpr ?_
    rw [List.map_append, List.map_map]
    have e : ((fun i : RItem => (i.key, i.side)) ∘ passRel (r.passKey k) (r.passNode k)) =
        fun i => (i.key, i.side) := by
      funext i; simp [passRel_key, passRel_side]
    rw [e]
    refine List.nodup_append.mpr ⟨hS.keyed.1, ?_, ?_⟩
    · split <;> simp [Record.passFar, Record.passNear]
    · intro x hx y hy hxy
      split at hy
      · next hf =>
        rw [hfr] at hf
        have hnone := Option.isNone_iff_eq_none.mp hf
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have hlt : i.key < r.keyBound := lt_keyBound_of_mem r (by
          simp only [Record.usedKeys, List.mem_append, List.mem_map]
          exact Or.inr ⟨i, hi, rfl⟩)
        simp only [Record.passFar, Record.passNear, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hy
        rcases hy with rfl | rfl <;> simp only [Prod.mk.injEq] at hxy <;> rw [hk' hnone] at hxy <;> omega
      · simp at hy
  · rcases List.mem_append.mp (hA.mem_iff.mp hit) with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have hold := hS.keyed.2 i hi
      rw [passRel_key, passRel_side]
      refine ⟨fun hs' => ?_, fun hn => ?_⟩
      · have := hold.1 hs'
        exact (passRec_crossingKeys_perm hS hs).symm.subset (List.mem_append_left _ this)
      · exact (passRec_readoutKeys_perm hS hs).symm.subset (hold.2 hn)
    · split at h
      · next hf =>
        have hκ : r.passKey k ∈ (r.passRec k).crossingKeys :=
          (passRec_crossingKeys_perm hS hs).symm.subset (by simp [hf])
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp [Record.passFar, Record.passNear, hκ]
      · simp at h

include hS hs in
/-- **Every item of a reading after the pass is an item of a tree.** -/
theorem passRec_itemsOfTrees : ∀ it ∈ (r.passRec k).allItems, it ∈ (r.passRec k).rtrees.flatMap RTree.ritems := by
  intro it hit
  have hR : ((r.passRec k).rtrees.flatMap RTree.ritems).Perm _ := passRec_ritems_perm hS hs
  refine hR.symm.subset ?_
  rcases List.mem_append.mp ((passRec_allItems_perm hS hs).mem_iff.mp hit) with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ (List.mem_map_of_mem (hS.itemsOfTrees i hi))
  · split at h
    · next hf =>
      simp only [hf, ite_true]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> simp [Record.passFar, Record.passNear]
    · simp at h

/-! ## The faces and the stretches -/

include hs in
/-- **The darts of the faces after the pass are distinct darts, each with its entry.** -/
theorem passRec_facesNodup (h : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
      ∀ f ∈ r.faces, f.2.1.length = f.1.length) :
    ((r.passRec k).faces.flatMap Prod.fst).Nodup ∧
      (∀ f ∈ (r.passRec k).faces, ∀ i ∈ f.1, i < (r.passRec k).graph.count) ∧
      ∀ f ∈ (r.passRec k).faces, f.2.1.length = f.1.length := by
  rw [passRec_faces hs.fz_ne, passRec_graph hs.fz_ne]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.flatMap_map]; exact h.1
  · intro f hf i hi
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact h.2.1 g hg i hi
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    simp

include hS hs in
/-- **The stretches after the pass are keyed by distinct darts, on shaded faces.** -/
theorem passRec_stretchesKeyed : ((r.passRec k).stretches.map Prod.fst).Nodup ∧
    (∀ s ∈ (r.passRec k).stretches, s.1 < (r.passRec k).graph.count) ∧
    ∀ s ∈ (r.passRec k).stretches, (r.passRec k).graph.shaded.getD s.1 false = true := by
  rw [passRec_stretches hs.fz_ne, passRec_graph hs.fz_ne]
  have hRk := (hs.R_inv k hs.k_lt).1
  have hkeys : ((moveStretch r.stretches (r.graph.L k) (r.graph.R k)).map Prod.fst) =
      r.stretches.map Prod.fst ++ if r.graph.R k ∈ r.stretches.map Prod.fst then [] else [r.graph.R k] := by
    unfold moveStretch
    rw [List.map_append, List.map_map]
    split <;> simp [Function.comp_def]
  have hmem : ∀ s ∈ moveStretch r.stretches (r.graph.L k) (r.graph.R k),
      s.1 ∈ r.stretches.map Prod.fst ∨ s.1 = r.graph.R k := by
    intro s hs'
    have := List.mem_map_of_mem (f := Prod.fst) hs'
    rw [hkeys, List.mem_append] at this
    rcases this with h | h
    · exact Or.inl h
    · split at h
      · simp at h
      · exact Or.inr (List.mem_singleton.mp h)
  refine ⟨?_, fun s hs' => ?_, fun s hs' => ?_⟩
  · rw [hkeys]
    split
    · simpa using hS.stretchesKeyed.1
    · next hn =>
      refine List.nodup_append.mpr ⟨hS.stretchesKeyed.1, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb; subst hab; exact hn ha
  · rcases hmem s hs' with h | h
    · obtain ⟨t, ht, e⟩ := List.mem_map.mp h
      rw [← e]; exact hS.stretchesKeyed.2 t ht
    · rw [h]; exact hRk
  · rcases hmem s hs' with h | h
    · obtain ⟨t, ht, e⟩ := List.mem_map.mp h
      rw [← e]; exact hS.stretchesShaded t ht
    · rw [h]; exact hs.shaded_Rk

include hS hs in
/-- **The entries after the pass start with the items of the stretches.** -/
theorem passRec_entriesStart : (r.passRec k).EntriesStart := by
  have h := hs.fz_ne
  intro f' hf' x hx
  rw [passRec_faces h] at hf'
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
  simp only [zip_map_self, List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hcount : i < r.graph.count := hS.facesNodup.2.1 f hf i hi
  obtain ⟨hRi, hRRi⟩ := hs.R_inv i hcount
  have hst : ∀ j, (r.passRec k).stretchItems j =
      (if j = r.graph.L k then [] else r.stretchItems j ++ if j = r.graph.R k then r.passMoved k else []) := by
    intro j
    unfold Record.stretchItems
    rw [passRec_stretches h, lookup_moveStretch _ (Ne.symm hs.Rk_ne)]
    split
    · simp
    · simp only [List.flatMap_append]
      split <;> simp [intervalItems, Record.passMoved, Record.passFz, Record.stretchOf]
  show (r.passRec k).stretchItems ((r.passRec k).graph.right.getD i 0) <+: r.passE k f i
  rw [passRec_graph h]
  show (r.passRec k).stretchItems (r.graph.R i) <+: r.passE k f i
  rw [hst]
  have hab := passA_ne_b hS hs
  by_cases hRl : r.graph.R i = r.graph.L k
  · rw [if_pos hRl]; exact List.nil_prefix
  · rw [if_neg hRl]
    have hia : i ≠ r.passA k := by
      intro e; apply hRl; rw [e]; exact passR_a hs
    have hpre := stretch_prefix hS hf hi
    have hpre' : r.stretchItems (r.graph.R i) <+: r.passO k f i := by
      obtain ⟨t, ht⟩ := hpre
      refine ⟨t.map (passRel (r.passKey k) (r.passNode k)), ?_⟩
      unfold Record.passO
      rw [← ht, List.map_append, passRel_stretchItems hS hs]
    by_cases hRk : r.graph.R i = r.graph.R k
    · have hik : i = k := by
        have := hs.R_inv k hs.k_lt
        rw [← hRRi, hRk, this.2]
      subst i
      rw [if_pos rfl, passE_k f (Ne.symm hs.a_ne), passO_k_take hS hs hf hi]
      exact ⟨(if r.passFresh k then [r.passFar k] else []) ++ (r.passO k f k).drop (r.passNR k) ++
        (if r.passFresh k ∧ k = r.passB k then [r.passNear k] else []), by simp only [List.append_assoc]⟩
    · rw [if_neg hRk, List.append_nil]
      by_cases hik : i = k
      · exact absurd (hik ▸ rfl) hRk
      · by_cases hib : i = r.passB k
        · subst hib
          rw [passE_b f hik hia]
          exact hpre'.trans (List.prefix_append _ _)
        · rw [passE_other f hik hia hib]
          exact hpre'

end SymPlGH.Paper.Section14Record
