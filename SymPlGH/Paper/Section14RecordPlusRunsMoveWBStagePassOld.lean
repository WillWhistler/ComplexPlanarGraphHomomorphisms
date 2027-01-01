module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassHide

/-!
# The pass of a deleted corner below a crossing, against a pass by a new crossing (Theorem 14.10, `Clearing`)

Let a crossing `κ` (by the node `p`) lie directly above the corner leaf of `k`. The pass by a new crossing with the
key `K' = r.keyBound` on a node `P₂` (`Record.passFreshE`) and the pass at `k` (`Record.passRec`) read, dart by
dart, the same items once the crossings `κ` and `K'` are merged into a new key `K' + 1` by the node of the pass and
that key is renamed `κ` (`passE_eq_merge`); the entries of the pass by a new crossing are in groups for the merging
(`passFreshE_segs`). The two passes have the same expressions (`passRec_exprs_hidden`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **An item with its key renamed.** -/
def keySwapI (σ : ℕ → ℕ) (it : RItem) : RItem := ⟨σ it.key, it.side, it.node⟩

/-- **The entries of a pass by a new crossing with the key `r.keyBound` on the node `P₂`.** -/
def Record.passFreshE (r : Record) (k P₂ : ℕ) (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  passEntry (faceItems f) k (r.passA k) (r.passB k) (r.passNR k) (r.passMoved k).length (r.passMoved k) r.keyBound P₂
    true i

section Entries

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

theorem passHidden_passE (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) :
    (r.passHidden k).passE k f i = r.passFreshE k (r.passWy k).2 f i := by
  unfold Record.passE Record.passFreshE
  rw [passHidden_passKey, passHidden_passNode, passHidden_passFresh]; rfl

theorem passFreshE_other (P₂ : ℕ) (f : List ℕ × List (List RItem) × ℕ) {i : ℕ} (hk : i ≠ k) (ha : i ≠ r.passA k)
    (hb : i ≠ r.passB k) : r.passFreshE k P₂ f i = (faceItems f i).map (passRel r.keyBound P₂) := by
  unfold Record.passFreshE passEntry
  simp only [hk, ha, hb, ite_false, and_false]
  rfl

theorem passFreshE_a (P₂ : ℕ) (f : List ℕ × List (List RItem) × ℕ) (hk : r.passA k ≠ k)
    (hb : r.passA k ≠ r.passB k) :
    r.passFreshE k P₂ f (r.passA k) = ((faceItems f (r.passA k)).map (passRel r.keyBound P₂)).drop (r.passMoved k).length := by
  unfold Record.passFreshE passEntry
  simp only [hk, hb, ite_false, and_false, ite_true]
  rfl

theorem passFreshE_k (P₂ : ℕ) (f : List ℕ × List (List RItem) × ℕ) (ha : k ≠ r.passA k) (hb : k ≠ r.passB k) :
    r.passFreshE k P₂ f k = ((faceItems f k).map (passRel r.keyBound P₂)).take (r.passNR k) ++ r.passMoved k ++
      [⟨r.keyBound, some true, P₂⟩] ++ ((faceItems f k).map (passRel r.keyBound P₂)).drop (r.passNR k) := by
  unfold Record.passFreshE passEntry
  simp only [if_neg ha, ite_true, hb, and_false, ite_false]
  rfl

theorem passFreshE_b (P₂ : ℕ) (f : List ℕ × List (List RItem) × ℕ) (hk : r.passB k ≠ k) (ha : r.passB k ≠ r.passA k) :
    r.passFreshE k P₂ f (r.passB k) = (faceItems f (r.passB k)).map (passRel r.keyBound P₂) ++
      [⟨r.keyBound, some false, P₂⟩] := by
  unfold Record.passFreshE passEntry
  simp only [if_neg ha, if_neg hk, and_true, ite_true]
  rfl

/-! ## Items free of the merged keys -/

theorem merge_swap_free {Kq κ K' n : ℕ} {l : List RItem} (h : ∀ it ∈ l, it.key ≠ κ ∧ it.key ≠ K' ∧ it.key ≠ Kq) :
    ((NormStep.merge Kq κ K' 0 0 n).applyItems l).map (keySwapI (Equiv.swap Kq κ)) = l := by
  rw [applyItems_merge_free (fun it hit ht => by
    rcases ht.1 with e | e
    · exact (h it hit).1 e
    · exact (h it hit).2.1 e)]
  refine (List.map_congr_left (g := fun x => x) fun it hit => ?_).trans (List.map_id' _)
  simp [keySwapI, Equiv.swap_apply_of_ne_of_ne (h it hit).2.2 (h it hit).1]

theorem merge_append (Kq κ K' n : ℕ) (l₁ l₂ : List RItem) :
    (NormStep.merge Kq κ K' 0 0 n).applyItems (l₁ ++ l₂) =
      (NormStep.merge Kq κ K' 0 0 n).applyItems l₁ ++ (NormStep.merge Kq κ K' 0 0 n).applyItems l₂ := by
  simp only [NormStep.applyItems, List.filterMap_append]

theorem merge_cons (Kq κ K' n : ℕ) (x : RItem) (l : List RItem) :
    (NormStep.merge Kq κ K' 0 0 n).applyItems (x :: l) =
      (NormStep.merge Kq κ K' 0 0 n).applyItems [x] ++ (NormStep.merge Kq κ K' 0 0 n).applyItems l :=
  merge_append Kq κ K' n [x] l

theorem map_passRel_of_keys {κ p' : ℕ} {l : List RItem} (h : ∀ it ∈ l, it.key ≠ κ) : l.map (passRel κ p') = l :=
  (List.map_congr_left (g := fun x => x) fun it hit => passRel_of_key_ne (h it hit)).trans (List.map_id' _)

end Entries

/-! ## The entries of the two passes -/

section Old

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- The keys of the items of a record lie below the bound of the keys. -/
theorem key_lt_of_faceItems (hS : StageInv K letters r) {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces)
    {i : ℕ} (hi : i ∈ f.1) {it : RItem} (hit : it ∈ faceItems f i) : it.key < r.keyBound :=
  lt_keyBound_of_mem r (by
    simp only [Record.usedKeys, List.mem_append, List.mem_map]
    refine Or.inr ⟨it, ?_, rfl⟩
    show it ∈ r.allItems
    rw [allItems_eq_faceDarts hS]
    exact List.mem_flatMap.mpr ⟨(f, i), mem_faceDarts hff hi, hit⟩)

/-- **An item with the key of a crossing of the trees is a side.** -/
theorem side_of_crossKey (hS : StageInv K letters r) {κ : ℕ} (hκ : κ ∈ r.crossingKeys) {it : RItem}
    (hit : it ∈ r.allItems) (hk : it.key = κ) : it.side.isSome = true := by
  rcases h : it.side with _ | s
  · exfalso
    have hr := (hS.keyed.2 it hit).2 h
    rw [hk] at hr
    have hnd := (flatMap_keys_perm_split r.rtrees).nodup_iff.mp hS.keysNodup
    exact (List.nodup_append.mp hnd).2.2 _ hκ _ hr rfl
  · rfl

variable (hS : StageInv K letters r) (hs : PassSpot r k) {κ p : ℕ} {inv : Bool}
  (hfd : r.passFound k = some (κ, p, inv)) (hkW : ∀ f ∈ r.faces, r.passA k ∈ f.1 → k ∉ f.1)

include hS hs hfd in
theorem kappa_crossKey : κ ∈ r.crossingKeys := by
  obtain ⟨v, hv, -, hκ, -⟩ := passFound_spec hS hfd
  exact List.mem_flatMap.mpr ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hv), hκ⟩

include hS hs hfd in
/-- **Every item of a dart other than `k` and `b` has a key other than `κ` and below the bound of the keys.** -/
theorem keys_of_ne {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1)
    (hb : i ≠ r.passB k) (hk : i ≠ k) : ∀ it ∈ faceItems f i, it.key ≠ κ ∧ it.key < r.keyBound := by
  intro it hit
  refine ⟨fun e => passO_eq_of_ne hS hs hfd hff hi hb hk it hit ⟨e, ?_⟩, key_lt_of_faceItems hS hff hi hit⟩
  refine side_of_crossKey hS (kappa_crossKey hS hs hfd) ?_ e
  rw [allItems_eq_faceDarts hS]
  exact List.mem_flatMap.mpr ⟨(f, i), mem_faceDarts hff hi, hit⟩

include hS hs hkW in
theorem passB_ne_k : r.passB k ≠ k := by
  obtain ⟨fW, hfW, pre, post, he⟩ := hs.face_a
  intro e
  exact hkW fW hfW (by rw [he]; simp) (by rw [← e, he]; simp)

include hS hs hkW in
theorem passA_not_cupFace : r.passA k ∉ (r.passCupFace k).1 := by
  obtain ⟨h1, h2⟩ := passCupFace_mem hs.face_k
  exact fun ha => hkW _ h1 ha h2

include hS hs hkW in
theorem passB_not_cupFace : r.passB k ∉ (r.passCupFace k).1 := by
  obtain ⟨h1, h2⟩ := passCupFace_mem hs.face_k
  obtain ⟨fW, hfW, pre, post, he⟩ := hs.face_a
  intro hb
  have e := face_unique hS h1 hfW hb (by rw [he]; simp)
  exact hkW fW hfW (by rw [he]; simp) (by rw [← e]; exact h2)

include hS hs in
/-- The moved items have keys other than the key of the crossing of the pass, below the bound of the keys. -/
theorem passMoved_keys_old : ∀ it ∈ r.passMoved k, it.key ≠ r.passKey k ∧ it.key < r.keyBound := by
  intro it hit
  obtain ⟨fW, hfW, pre, post, he⟩ := hs.face_a
  have ha : r.passA k ∈ fW.1 := by rw [he]; simp
  have hpre : r.passMoved k <+: faceItems fW (r.passA k) := by
    obtain ⟨t, ht⟩ := stretch_prefix hS hfW ha
    rw [passR_a hs, stretchItems_lk] at ht
    exact ⟨t, ht⟩
  refine ⟨fun e => ?_, key_lt_of_faceItems hS hfW ha (hpre.subset hit)⟩
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp hit
  have htr : t.2 ∈ r.stretchTrees := by
    unfold Record.passFz Record.stretchOf at ht
    cases hl : r.stretches.lookup (r.graph.L k) with
    | none => simp [hl] at ht
    | some l =>
      simp only [hl, Option.getD_some] at ht
      obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.mp hl
      simp only [Record.stretchTrees, List.mem_flatMap, List.mem_map]
      exact ⟨(r.graph.L k, l), by rw [e']; simp, t, ht, rfl⟩
  exact passKey_not_stretch hS hs t.2 htr (e ▸ RTree.key_mem_ritems t.2 it hit')

include hS hs hfd hkW in
/-- **The pass at `k` reads, dart by dart, the pass by a new crossing with the two crossings merged and the key
renamed.** -/
theorem passE_eq_merge (P₂ : ℕ) {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    r.passE k f i = ((NormStep.merge (r.keyBound + 1) κ r.keyBound 0 0 (r.passNode k)).applyItems
      (r.passFreshE k P₂ f i)).map (keySwapI (Equiv.swap (r.keyBound + 1) κ)) := by
  obtain ⟨-, -, -, -, -, -, -, hfr, hkey, -⟩ := passWs_facts hS hs
  have hκ : r.passKey k = κ := hkey κ p inv hfd
  have hfresh : r.passFresh k = false := by rw [hfr, hfd]; rfl
  have hab := passA_ne_b hS hs
  have hak := hs.a_ne
  have hbk := passB_ne_k hS hs hkW
  have hκlt : κ < r.keyBound := lt_keyBound_of_mem r (by
      simp only [Record.usedKeys, List.mem_append]
      exact Or.inl ((flatMap_keys_perm_split r.rtrees).mem_iff.mpr
        (List.mem_append_left _ (kappa_crossKey hS hs hfd))))
  have hne : κ ≠ r.keyBound + 1 := by omega
  have hσ₁ : (Equiv.swap (r.keyBound + 1) κ) (r.keyBound + 1) = κ := Equiv.swap_apply_left _ _
  have free : ∀ l : List RItem, (∀ it ∈ l, it.key ≠ κ ∧ it.key < r.keyBound) →
      ((NormStep.merge (r.keyBound + 1) κ r.keyBound 0 0 (r.passNode k)).applyItems l).map
        (keySwapI (Equiv.swap (r.keyBound + 1) κ)) = l := fun l h =>
    merge_swap_free fun it hit => ⟨(h it hit).1, by have := (h it hit).2; omega, by have := (h it hit).2; omega⟩
  have rel0 : ∀ l : List RItem, (∀ it ∈ l, it.key ≠ κ ∧ it.key < r.keyBound) → l.map (passRel r.keyBound P₂) = l :=
    fun l h => map_passRel_of_keys fun it hit e => by have := (h it hit).2; omega
  have relκ : ∀ l : List RItem, (∀ it ∈ l, it.key ≠ κ ∧ it.key < r.keyBound) → l.map (passRel κ (r.passNode k)) = l :=
    fun l h => map_passRel_of_keys fun it hit => (h it hit).1
  have hsing₁ : ∀ (b : Bool) (x : ℕ), (NormStep.merge (r.keyBound + 1) κ r.keyBound 0 0 (r.passNode k)).applyItems
      [⟨κ, some b, x⟩] = [⟨r.keyBound + 1, some b, r.passNode k⟩] := by
    intro b x; simp [NormStep.applyItems]
  have hκK : κ ≠ r.keyBound := by omega
  have hsing₂ : ∀ (b : Bool) (x : ℕ), (NormStep.merge (r.keyBound + 1) κ r.keyBound 0 0 (r.passNode k)).applyItems
      [⟨r.keyBound, some b, x⟩] = [] := by
    intro b x; simp [NormStep.applyItems, Ne.symm hκK]
  have mem_all : ∀ {g : List ℕ × List (List RItem) × ℕ}, g ∈ r.faces → ∀ {j : ℕ}, j ∈ g.1 →
      ∀ {it : RItem}, it ∈ faceItems g j → it ∈ r.allItems := fun hg j hj it hit => by
    rw [allItems_eq_faceDarts hS]; exact List.mem_flatMap.mpr ⟨(_, j), mem_faceDarts hg hj, hit⟩
  have kfree : ∀ {l : List RItem}, (∀ it ∈ l, it ∈ r.allItems) → KFree κ l →
      ∀ it ∈ l, it.key ≠ κ := fun hall hkf it hit e =>
    hkf it hit ⟨e, side_of_crossKey hS (kappa_crossKey hS hs hfd) (hall it hit) e⟩
  by_cases h₁ : i = k
  · subst h₁
    obtain ⟨l, hl, hT, hL⟩ := passO_k hS hs hfd hff hi
    have hlen : ((faceItems f i).take (r.passNR i)).length = r.passNR i := by
      rw [List.length_take]; exact Nat.min_eq_left (passNR_le hS hff hi)
    have hTk : ∀ it ∈ (faceItems f i).take (r.passNR i), it.key ≠ κ ∧ it.key < r.keyBound := fun it hit =>
      ⟨kfree (fun x hx => mem_all hff hi (List.mem_of_mem_take hx)) hT it hit,
        key_lt_of_faceItems hS hff hi (List.mem_of_mem_take hit)⟩
    have hLk : ∀ it ∈ l, it.key ≠ κ ∧ it.key < r.keyBound := fun it hit =>
      ⟨kfree (fun x hx => mem_all hff hi (by rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
        (hL hbk) it hit,
        key_lt_of_faceItems hS hff hi (by rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hit))⟩
    have hM : ∀ it ∈ r.passMoved i, it.key ≠ κ ∧ it.key < r.keyBound := fun it hit =>
      ⟨hκ ▸ (passMoved_keys_old hS hs it hit).1, (passMoved_keys_old hS hs it hit).2⟩
    generalize hTd : (faceItems f i).take (r.passNR i) = T at hl hlen hTk
    rw [passE_k f (Ne.symm hak), passFreshE_k P₂ f (Ne.symm hak) (Ne.symm hbk), hfresh]
    simp only [Bool.false_eq_true, ite_false, false_and, List.append_nil]
    unfold Record.passO
    rw [hκ, hl, List.map_append, List.map_append, List.map_cons, List.map_cons,
      List.take_left' (by rw [List.length_map]; exact hlen), List.take_left' (by rw [List.length_map]; exact hlen),
      List.drop_left' (by rw [List.length_map]; exact hlen), List.drop_left' (by rw [List.length_map]; exact hlen),
      relκ _ hTk, relκ _ hLk, rel0 _ hTk, rel0 _ hLk]
    have e1 : passRel κ (r.passNode i) (oldFar κ p) = ⟨κ, some true, r.passNode i⟩ := by simp [passRel, oldFar]
    have e2 : passRel r.keyBound P₂ (oldFar κ p) = ⟨κ, some true, p⟩ := by simp [passRel, oldFar, hκK]
    rw [e1, e2]
    simp only [List.cons_append, List.nil_append, List.append_assoc, merge_append, merge_cons, List.map_append,
      free _ hTk, free _ hM, hsing₁, hsing₂]
    simp [keySwapI, hσ₁]
    exact (free _ hLk).symm
  by_cases h₂ : i = r.passB k
  · subst h₂
    obtain ⟨l, hl, hL⟩ := passO_b hS hs hfd hff hi
    have hLk : ∀ it ∈ l, it.key ≠ κ ∧ it.key < r.keyBound := fun it hit =>
      ⟨kfree (fun x hx => mem_all hff hi (by rw [hl]; exact List.mem_append_left _ hx)) (hL hbk) it hit,
        key_lt_of_faceItems hS hff hi (by rw [hl]; exact List.mem_append_left _ hit)⟩
    rw [passE_b f hbk (Ne.symm hab), passFreshE_b P₂ f hbk (Ne.symm hab), hfresh]
    simp only [Bool.false_eq_true, ite_false, List.append_nil]
    unfold Record.passO
    rw [hκ, hl, List.map_append, List.map_append, relκ _ hLk, rel0 _ hLk]
    have e1 : passRel κ (r.passNode k) (oldNear κ p) = ⟨κ, some false, r.passNode k⟩ := by simp [passRel, oldNear]
    have e2 : passRel r.keyBound P₂ (oldNear κ p) = ⟨κ, some false, p⟩ := by simp [passRel, oldNear, hκK]
    simp only [List.map_cons, List.map_nil, e1, e2]
    simp only [merge_append, merge_cons, List.map_append, free _ hLk, hsing₁, hsing₂]
    simp [keySwapI, hσ₁]
  have hO := keys_of_ne hS hs hfd hff hi h₂ h₁
  by_cases h₃ : i = r.passA k
  · subst h₃
    rw [passE_a f hak hab, passFreshE_a P₂ f hak hab]
    unfold Record.passO
    rw [hκ, relκ _ hO, rel0 _ hO, free _ (fun it hit => hO it (List.mem_of_mem_drop hit))]
  · rw [passE_other f h₁ h₃ h₂, passFreshE_other P₂ f h₁ h₃ h₂]
    unfold Record.passO
    rw [hκ, relκ _ hO, rel0 _ hO, free _ hO]

include hS hs hfd hkW in
/-- **The entries of the pass by a new crossing are in groups for the merging** of `κ` with the new crossing. -/
theorem passFreshE_segs (P₂ : ℕ) {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    MergeSegs κ r.keyBound p P₂ (r.passFreshE k P₂ f i) := by
  have hab := passA_ne_b hS hs
  have hak := hs.a_ne
  have hbk := passB_ne_k hS hs hkW
  have mem_all : ∀ {it : RItem}, it ∈ faceItems f i → it ∈ r.allItems := fun hit => by
    rw [allItems_eq_faceDarts hS]; exact List.mem_flatMap.mpr ⟨(_, i), mem_faceDarts hff hi, hit⟩
  have free : ∀ l : List RItem, (∀ it ∈ l, it.key ≠ κ ∧ it.key < r.keyBound) → ∀ it ∈ l, ¬ MergeTouch κ r.keyBound it :=
    fun l h it hit ht => by
      rcases ht.1 with e | e
      · exact (h it hit).1 e
      · have := (h it hit).2; omega
  have rel0 : ∀ l : List RItem, (∀ it ∈ l, it.key ≠ κ ∧ it.key < r.keyBound) → l.map (passRel r.keyBound P₂) = l :=
    fun l h => map_passRel_of_keys fun it hit e => by have := (h it hit).2; omega
  have kfree : ∀ {l : List RItem}, (∀ it ∈ l, it ∈ r.allItems) → KFree κ l → ∀ it ∈ l, it.key ≠ κ :=
    fun hall hkf it hit e => hkf it hit ⟨e, side_of_crossKey hS (kappa_crossKey hS hs hfd) (hall it hit) e⟩
  have hκK : κ < r.keyBound := lt_keyBound_of_mem r (by
      simp only [Record.usedKeys, List.mem_append]
      exact Or.inl ((flatMap_keys_perm_split r.rtrees).mem_iff.mpr
        (List.mem_append_left _ (kappa_crossKey hS hs hfd))))
  obtain ⟨-, -, -, -, -, -, -, -, hkey, -⟩ := passWs_facts hS hs
  have hκ : r.passKey k = κ := hkey κ p inv hfd
  by_cases h₁ : i = k
  · subst h₁
    obtain ⟨l, hl, hT, hL⟩ := passO_k hS hs hfd hff hi
    have hlen : ((faceItems f i).take (r.passNR i)).length = r.passNR i := by
      rw [List.length_take]; exact Nat.min_eq_left (passNR_le hS hff hi)
    have hTk : ∀ it ∈ (faceItems f i).take (r.passNR i), it.key ≠ κ ∧ it.key < r.keyBound := fun it hit =>
      ⟨kfree (fun x hx => mem_all (List.mem_of_mem_take hx)) hT it hit,
        key_lt_of_faceItems hS hff hi (List.mem_of_mem_take hit)⟩
    have hLk : ∀ it ∈ l, it.key ≠ κ ∧ it.key < r.keyBound := fun it hit =>
      ⟨kfree (fun x hx => mem_all (by rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
        (hL hbk) it hit,
        key_lt_of_faceItems hS hff hi (by rw [hl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hit))⟩
    have hM : ∀ it ∈ r.passMoved i, it.key ≠ κ ∧ it.key < r.keyBound := fun it hit =>
      ⟨hκ ▸ (passMoved_keys_old hS hs it hit).1, (passMoved_keys_old hS hs it hit).2⟩
    generalize hTd : (faceItems f i).take (r.passNR i) = T at hl hlen hTk
    rw [passFreshE_k P₂ f (Ne.symm hak) (Ne.symm hbk), hl, List.map_append, List.map_cons,
      List.take_left' (by rw [List.length_map]; exact hlen), List.drop_left' (by rw [List.length_map]; exact hlen),
      rel0 _ hTk, rel0 _ hLk]
    have e2 : passRel r.keyBound P₂ (oldFar κ p) = ⟨κ, some true, p⟩ := by
      simp [passRel, oldFar, show κ ≠ r.keyBound by omega]
    rw [e2]
    refine ⟨[T, r.passMoved i, [⟨r.keyBound, some true, P₂⟩, ⟨κ, some true, p⟩], l], by simp, ?_⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact .inl (free _ hTk)
    · exact .inl (free _ hM)
    · exact .inr (.inr rfl)
    · exact .inl (free _ hLk)
  by_cases h₂ : i = r.passB k
  · subst h₂
    obtain ⟨l, hl, hL⟩ := passO_b hS hs hfd hff hi
    have hLk : ∀ it ∈ l, it.key ≠ κ ∧ it.key < r.keyBound := fun it hit =>
      ⟨kfree (fun x hx => mem_all (by rw [hl]; exact List.mem_append_left _ hx)) (hL hbk) it hit,
        key_lt_of_faceItems hS hff hi (by rw [hl]; exact List.mem_append_left _ hit)⟩
    rw [passFreshE_b P₂ f hbk (Ne.symm hab), hl, List.map_append, rel0 _ hLk]
    have e2 : passRel r.keyBound P₂ (oldNear κ p) = ⟨κ, some false, p⟩ := by
      simp [passRel, oldNear, show κ ≠ r.keyBound by omega]
    simp only [List.map_cons, List.map_nil, e2]
    refine ⟨[l, [⟨κ, some false, p⟩, ⟨r.keyBound, some false, P₂⟩]], by simp, ?_⟩
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact .inl (free _ hLk)
    · exact .inr (.inl rfl)
  have hO := keys_of_ne hS hs hfd hff hi h₂ h₁
  by_cases h₃ : i = r.passA k
  · subst h₃
    rw [passFreshE_a P₂ f hak hab, rel0 _ hO]
    exact ⟨[(faceItems f (r.passA k)).drop (r.passMoved k).length], by simp, fun g hg => by
      rw [List.mem_singleton] at hg; subst hg
      exact .inl (free _ fun it hit => hO it (List.mem_of_mem_drop hit))⟩
  · rw [passFreshE_other P₂ f h₁ h₃ h₂, rel0 _ hO]
    exact ⟨[faceItems f i], by simp, fun g hg => by
      rw [List.mem_singleton] at hg; subst hg; exact .inl (free _ hO)⟩

include hS hs hkW in
/-- **The items of the pass by a new crossing** have keys below the bound, or the new key. -/
theorem passFreshE_keys (P₂ : ℕ) {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    ∀ it ∈ r.passFreshE k P₂ f i, it.key < r.keyBound ∨ (it.key = r.keyBound ∧ it.side.isSome = true ∧ it.node = P₂) := by
  intro it hit
  have hrel : ∀ x ∈ (faceItems f i).map (passRel r.keyBound P₂), x.key < r.keyBound := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [passRel_key]; exact key_lt_of_faceItems hS hff hi hy
  have hab := passA_ne_b hS hs
  have hak := hs.a_ne
  have hbk := passB_ne_k hS hs hkW
  by_cases h₁ : i = k
  · subst h₁
    rw [passFreshE_k P₂ f (Ne.symm hak) (Ne.symm hbk)] at hit
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with ((h | h) | h) | h
    · exact .inl (hrel _ (List.mem_of_mem_take h))
    · exact .inl (passMoved_keys_old hS hs _ h).2
    · subst h; exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl (hrel _ (List.mem_of_mem_drop h))
  by_cases h₂ : i = r.passB k
  · subst h₂
    rw [passFreshE_b P₂ f hbk (Ne.symm hab)] at hit
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with h | h
    · exact .inl (hrel _ h)
    · subst h; exact .inr ⟨rfl, rfl, rfl⟩
  by_cases h₃ : i = r.passA k
  · subst h₃
    rw [passFreshE_a P₂ f hak hab] at hit
    exact .inl (hrel _ (List.mem_of_mem_drop hit))
  · rw [passFreshE_other P₂ f h₁ h₃ h₂] at hit
    exact .inl (hrel _ hit)

end Old

end SymPlGH.Paper.Section14Record
