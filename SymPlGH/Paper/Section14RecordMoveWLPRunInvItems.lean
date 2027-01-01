module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvKeys
public import SymPlGH.Paper.Section14RecordItemKs

/-!
# The items after the move at an unshaded doubled leaf (proof of Lemma 14.23)

The move of Lemma 14.11 on records (`wlpStep`) drops the bigon, whose reading is the items of the hanging trees of
the leaf (`Record.leafNew` without the readout) and the near side of the crossing by `U` (`leafNear`); the face beyond
the leg of `P_z` loses the far side of `U` and gains, in the entry of `P_z` after the items of the stretch on the
edge before `P_z`, the items of the hanging trees of the leaf and the readout leaf of (B2) (`Record.leafEntries`).
Every other face keeps its entries.

So the items after the move are those of the untouched faces, those of the face beyond without the far side of `U`,
and the new ones (`wlpStep_allItems_perm`); the items of the record are those of the untouched faces, of the face
beyond and of the bigon (`allItems_perm`). The items after the move are keyed (`wlpStep_itemsKeyed`) and are items of
the trees (`wlpStep_itemsOfTrees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The entries after the move -/

/-- The items of the hanging trees of the leaf and of the readout leaf of (B2), written into the face beyond. -/
def Record.leafNew (lk : LeafEmission) (r : Record) (d : ℕ) : List RItem :=
  (r.leafInterval d).flatMap (fun t => t.2.ritems) ++ readoutItems (r.leafReadout lk d)



/-- The number of items of the stretch on the edge before `P_z`. -/
abbrev Record.leafMF (r : Record) (d : ℕ) : ℕ := (r.stretchItems (r.graph.R (r.graph.leafKi d))).length

/-- The position of the entry of `P_z` in the face beyond. -/
abbrev Record.leafIdx (r : Record) (d : ℕ) : ℕ := (r.faceWith (r.graph.leafKi d)).1.idxOf (r.graph.leafKi d)

/-- **The entries of the face beyond after the move.** -/
def Record.leafEntries (lk : LeafEmission) (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool))
    (f : List ℕ × List (List RItem) × ℕ) : List (List RItem) :=
  (f.2.1.map (dropSide U true)).modify (r.leafIdx d)
    (fun e => e.take (r.leafMF d) ++ r.leafNew lk d ++ e.drop (r.leafMF d))

variable {lk : LeafEmission} {r r' : Record} {d : ℕ} {K : RecordKit} {letters : List ℕ}
  {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    {ops : KitFormOps K Kt letters bank Gen}

/-- **The faces after the move**, with their entries. -/
theorem wlpStep_faces_eq (h : wlpStep ops lk r d = some r') :
    ∃ U cz th c, hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th) ∧
      r'.faces = r.faces.filterMap (fun f => if d ∈ f.1 then none
          else if r.graph.leafKi d ∈ f.1 then some (f.1.map (r.graph.leafRank d), r.leafEntries lk d U f, c)
          else some (f.1.map (r.graph.leafRank d), f.2.1, f.2.2)) := by
  unfold wlpStep at h
  rcases hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) with _ | ⟨U, cz, th⟩
  · simp only [hs] at h; exact absurd h (by simp)
  · simp only [hs, Option.some.injEq] at h
    subst h
    exact ⟨U, cz, th, _, rfl, rfl⟩

/-! ## Lists of faces -/

/-- The faces that contain a dart, when the darts of the faces are distinct: one. -/
theorem filter_faces_eq {F : Type} (ds : F → List ℕ) :
    ∀ (l : List F) (x : F) (i : ℕ), (l.flatMap ds).Nodup → x ∈ l → i ∈ ds x →
      l.filter (fun f => decide (i ∈ ds f)) = [x]
  | [], _, _, _, hx, _ => by simp at hx
  | y :: l, x, i, hnd, hx, hi => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨-, hnd', hdis⟩ := hnd
    rw [List.filter_cons]
    by_cases hy : i ∈ ds y
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hy))]
      have hnone : l.filter (fun f => decide (i ∈ ds f)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro f hf hif
        exact hdis i hy i (List.mem_flatMap.mpr ⟨f, hf, by simpa using hif⟩) rfl
      rw [hnone]
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact absurd (List.mem_flatMap.mpr ⟨x, hx, hi⟩) fun h => hdis i hy i h rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hy))]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hi hy
      · exact filter_faces_eq ds l x i hnd' hx hi

/-- Joining over a list in which one entry has a property: the entries without it, then that entry. -/
theorem flatMap_perm_of_filter {F β : Type} (P : F → Bool) (h : F → List β) :
    ∀ (l : List F) (x : F), l.filter P = [x] →
      (l.flatMap h).Perm (l.flatMap (fun f => if P f then [] else h f) ++ h x)
  | [], _, hl => by simp at hl
  | y :: l, x, hl => by
    rw [List.filter_cons] at hl
    rw [List.flatMap_cons, List.flatMap_cons]
    by_cases hy : P y = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hy)] at hl
      simp only [List.cons.injEq] at hl
      obtain ⟨rfl, hnil⟩ := hl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hy), List.nil_append]
      have e : l.flatMap (fun f => if P f then [] else h f) = l.flatMap h := by
        refine List.flatMap_congr fun f hf => ?_
        have : P f = false := by
          by_contra hc
          have : f ∈ l.filter P := List.mem_filter.mpr ⟨hf, by simpa using hc⟩
          rw [hnil] at this; simp at this
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [this]))]
      rw [e]; exact List.perm_append_comm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hy)] at hl
      rw [ite_eq_right_of_eq_false _ _ (eq_false hy), List.append_assoc]
      exact List.Perm.append_left _ (flatMap_perm_of_filter P h l x hl)

/-- A changed entry of a list of lists, joined: the old entries joined, and the inserted items. -/
theorem modify_flatten_perm {α : Type} (m : ℕ) (N : List α) :
    ∀ (l : List (List α)) (i : ℕ), i < l.length →
      (l.modify i (fun e => e.take m ++ N ++ e.drop m)).flatten.Perm (l.flatten ++ N)
  | [], _, h => by simp at h
  | e :: l, 0, _ => by
    rw [List.modify_zero_cons, List.flatten_cons, List.flatten_cons]
    have p : (e.take m ++ N ++ e.drop m).Perm (e ++ N) := by
      rw [List.append_assoc]
      refine (List.Perm.append_left _ List.perm_append_comm).trans ?_
      rw [← List.append_assoc, List.take_append_drop]
    refine (p.append_right _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  | e :: l, i + 1, h => by
    rw [List.modify_succ_cons, List.flatten_cons, List.flatten_cons, List.append_assoc]
    exact List.Perm.append_left _ (modify_flatten_perm m N l i (by simpa using h))

theorem flatten_map_dropSide (U : Option (ℕ × ℕ × Bool)) (b : Bool) (l : List (List RItem)) :
    (l.map (dropSide U b)).flatten = dropSide U b l.flatten := by
  induction l with
  | nil => rcases U with _ | ⟨k, p, inv⟩ <;> rfl
  | cons e l ih =>
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, ih]
    rcases U with _ | ⟨k, p, inv⟩
    · rfl
    · simp only [dropSide, List.filter_append]

/-! ## The items -/

/-- **The shape of the faces at the leaf** that the move reads: the bigon (the face of `d`) and the face beyond the
leg of `P_z` (the face of `P_z`) are faces of the record, the face beyond is not the bigon, and the bigon reads the
items of the hanging trees of the leaf and the near side of `U`, while the face beyond reads the far side of `U`
in the entry of `P_z`, right after the items of the stretch on the edge before `P_z`. -/
structure LeafFaces (r : Record) (d : ℕ) (U : Option (ℕ × ℕ × Bool)) : Prop where
  bigon : r.faceWith d ∈ r.faces ∧ d ∈ (r.faceWith d).1
  beyond : r.faceWith (r.graph.leafKi d) ∈ r.faces ∧ r.graph.leafKi d ∈ (r.faceWith (r.graph.leafKi d)).1 ∧
    d ∉ (r.faceWith (r.graph.leafKi d)).1
  bigonItems : ((r.faceWith d).2.1.flatten).Perm ((r.leafInterval d).flatMap (fun t => t.2.ritems) ++ leafNear U)
  farItem : ∃ e rest, (r.faceWith (r.graph.leafKi d)).2.1[r.leafIdx d]? = some e ∧
    e.drop (r.leafMF d) = leafFar U ++ rest

/-- The items of the faces that are neither the bigon nor the face beyond. -/
def Record.leafOther (r : Record) (d : ℕ) : List RItem :=
  r.faces.flatMap fun f => if decide (r.graph.leafKi d ∈ f.1) then [] else
    if decide (d ∈ f.1) then [] else f.2.1.flatten

theorem Record.allItems_eq (r : Record) : r.allItems = r.faces.flatMap fun f => f.2.1.flatten := rfl

/-- **The items of the record**: those of the other faces, of the face beyond and of the bigon. -/
theorem allItems_perm (hI : StageInv K letters r) {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    r.allItems.Perm (r.leafOther d ++ (r.faceWith (r.graph.leafKi d)).2.1.flatten ++ (r.faceWith d).2.1.flatten) := by
  have hnd := hI.facesNodup.1
  have fB := filter_faces_eq Prod.fst r.faces _ d hnd hF.bigon.1 hF.bigon.2
  have fY := filter_faces_eq Prod.fst r.faces _ _ hnd hF.beyond.1 hF.beyond.2.1
  have p₁ := flatMap_perm_of_filter (fun f => decide (d ∈ f.1)) (fun f => f.2.1.flatten) r.faces _ fB
  have p₂ := flatMap_perm_of_filter (fun f => decide (r.graph.leafKi d ∈ f.1))
    (fun f => if decide (d ∈ f.1) then [] else f.2.1.flatten) r.faces _ fY
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hF.beyond.2.2))] at p₂
  rw [Record.allItems_eq]
  exact p₁.trans (p₂.append_right _)

/-- **The items after the move**: those of the other faces, of the face beyond without the far side of `U`, and the
new ones. -/
theorem wlpStep_allItems_perm (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') {U : Option (ℕ × ℕ × Bool)}
    {cz : ℕ} {th : RForest} (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th))
    (hF : LeafFaces r d U) :
    r'.allItems.Perm (r.leafOther d ++ dropSide U true (r.faceWith (r.graph.leafKi d)).2.1.flatten ++
      r.leafNew lk d) := by
  obtain ⟨U', cz', th', c, hs', hf⟩ := wlpStep_faces_eq h
  rw [hs] at hs'
  simp only [Option.some.injEq, Prod.mk.injEq] at hs'
  obtain ⟨rfl, -, -⟩ := hs'
  have hnd := hI.facesNodup.1
  set ki := r.graph.leafKi d
  set Y := r.faceWith ki
  have e : r'.allItems = r.faces.flatMap fun f => if decide (d ∈ f.1) then [] else
      if decide (ki ∈ f.1) then (r.leafEntries lk d U f).flatten else f.2.1.flatten := by
    rw [Record.allItems_eq, hf]
    induction r.faces with
    | nil => rfl
    | cons f fs ih =>
      rw [List.filterMap_cons, List.flatMap_cons]
      by_cases hd : d ∈ f.1
      · simp only [hd, ite_true, decide_true]; simpa using ih
      · by_cases hk : ki ∈ f.1 <;> simp only [hd, hk, ite_true, ite_false, decide_true, decide_false,
          List.flatMap_cons, ih, Bool.false_eq_true]
  rw [e]
  have fY := filter_faces_eq Prod.fst r.faces _ _ hnd hF.beyond.1 hF.beyond.2.1
  have p := flatMap_perm_of_filter (fun f => decide (ki ∈ f.1))
    (fun f => if decide (d ∈ f.1) then [] else
      if decide (ki ∈ f.1) then (r.leafEntries lk d U f).flatten else f.2.1.flatten) r.faces _ fY
  have e₁ : (r.faces.flatMap fun f => if decide (ki ∈ f.1) = true then [] else
      (if decide (d ∈ f.1) then [] else if decide (ki ∈ f.1) then (r.leafEntries lk d U f).flatten
        else f.2.1.flatten)) = r.leafOther d := by
    unfold Record.leafOther
    refine List.flatMap_congr fun f _ => ?_
    by_cases hk : ki ∈ f.1 <;> by_cases hd : d ∈ f.1 <;> simp [hk, hd, ki]
  rw [e₁] at p
  refine p.trans ?_
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hF.beyond.2.2)),
    ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hF.beyond.2.1)), List.append_assoc]
  refine List.Perm.append_left _ ?_
  unfold Record.leafEntries
  have hi : r.leafIdx d < (Y.2.1.map (dropSide U true)).length := by
    rw [List.length_map, hI.facesNodup.2.2 Y hF.beyond.1]
    exact List.idxOf_lt_length_of_mem hF.beyond.2.1
  refine (modify_flatten_perm _ _ _ _ hi).trans ?_
  rw [flatten_map_dropSide]

theorem mem_dropSide {U : Option (ℕ × ℕ × Bool)} {b : Bool} {l : List RItem} {it : RItem}
    (h : it ∈ dropSide U b l) : it ∈ l ∧ ∀ k p inv, U = some (k, p, inv) → ¬ (it.key = k ∧ it.side = some b) := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact ⟨h, by simp⟩
  · simp only [dropSide, List.mem_filter, isSide, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at h
    refine ⟨h.1, ?_⟩
    rintro k' p' inv' e ⟨h₁, h₂⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, -, -⟩ := e
    rcases h.2 with h' | h' <;> contradiction

theorem dropSide_sublist (U : Option (ℕ × ℕ × Bool)) (b : Bool) (l : List RItem) : (dropSide U b l).Sublist l := by
  rcases U with _ | ⟨k, p, inv⟩
  · exact List.Sublist.refl _
  · exact List.filter_sublist

theorem lt_freshKey_of_item (r : Record) {it : RItem} (h : it ∈ r.allItems) : it.key < r.freshKey := by
  unfold Record.freshKey
  have := le_foldr_max_of_mem (List.mem_append_right (r.trees.flatMap RTree.keys) (List.mem_map_of_mem (f := RItem.key) h))
  omega

theorem readoutItems_leafReadout (lk : LeafEmission) (r : Record) (d : ℕ) :
    ∀ it ∈ readoutItems (r.leafReadout lk d), it.key = r.freshKey ∧ it.side = none := by
  intro it hit
  unfold Record.leafReadout at hit
  cases hx : lk.readout r d with
  | none => simp [hx, readoutItems] at hit
  | some x =>
    simp only [hx, Option.map_some, readoutItems, List.mem_singleton] at hit
    subst hit; exact ⟨rfl, rfl⟩

/-- The far side of `U` is an item of the face beyond. -/
theorem LeafFaces.far_mem {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    ∀ it ∈ leafFar U, it ∈ (r.faceWith (r.graph.leafKi d)).2.1.flatten := by
  intro it hit
  obtain ⟨e, rest, he, hd⟩ := hF.farItem
  have : it ∈ e := by
    have h1 : it ∈ e.drop (r.leafMF d) := by rw [hd]; exact List.mem_append_left _ hit
    exact List.mem_of_mem_drop h1
  exact List.mem_flatten.mpr ⟨e, List.mem_of_getElem? he, this⟩

/-- **The keys and sides of the items after the move are distinct.** -/
theorem wlpStep_items_nodup (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') {U : Option (ℕ × ℕ × Bool)}
    {cz : ℕ} {th : RForest} (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th))
    (hF : LeafFaces r d U) : (r'.allItems.map RItem.ks).Nodup := by
  have hold := ((allItems_perm hI hF).map RItem.ks).nodup_iff.mp hI.keyed.1
  refine ((wlpStep_allItems_perm hI h hs hF).map RItem.ks).nodup_iff.mpr ?_
  have hB := (hF.bigonItems.map RItem.ks)
  rw [List.map_append, List.map_append] at hold
  rw [List.map_append, List.map_append]
  have hold' := (List.Perm.append_left _ hB).nodup_iff.mp hold
  rw [List.map_append] at hold'
  -- the old items without the far side of `U` and the near side
  have hsub : (r.leafOther d ++ dropSide U true (r.faceWith (r.graph.leafKi d)).2.1.flatten ++
      (r.leafInterval d).flatMap (fun t => t.2.ritems)).map RItem.ks |>.Sublist
      ((r.leafOther d).map RItem.ks ++ ((r.faceWith (r.graph.leafKi d)).2.1.flatten).map RItem.ks ++
        (((r.leafInterval d).flatMap fun t => t.2.ritems).map RItem.ks ++ (leafNear U).map RItem.ks)) := by
    rw [List.map_append, List.map_append]
    refine List.Sublist.append (List.Sublist.append (List.Sublist.refl _) ((dropSide_sublist _ _ _).map _)) ?_
    exact List.sublist_append_left _ _
  have hnd₁ := hold'.sublist hsub
  unfold Record.leafNew
  rw [List.map_append, ← List.append_assoc]
  rw [List.map_append, List.map_append] at hnd₁
  rw [List.nodup_append]
  refine ⟨hnd₁, ?_, ?_⟩
  · have := readoutItems_leafReadout lk r d
    unfold Record.leafReadout at this ⊢
    cases hx : lk.readout r d <;> simp [readoutItems]
  · intro a ha b hb e
    subst e
    rw [List.mem_map] at hb
    obtain ⟨itb, hitb, rfl⟩ := hb
    obtain ⟨hk, -⟩ := readoutItems_leafReadout lk r d itb hitb
    rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map] at ha
    have key_lt : ∀ it, it ∈ r.allItems → it.key < r.freshKey := fun it hit => lt_freshKey_of_item r hit
    have hall := (allItems_perm hI hF).symm
    rcases ha with (⟨it, hit, e⟩ | ⟨it, hit, e⟩) | ⟨it, hit, e⟩
    · have : it ∈ r.allItems := hall.subset (List.mem_append_left _ (List.mem_append_left _ hit))
      have := key_lt it this
      simp only [RItem.ks, Prod.mk.injEq] at e
      omega
    · have : it ∈ r.allItems :=
        hall.subset (List.mem_append_left _ (List.mem_append_right _ (mem_dropSide hit).1))
      have := key_lt it this
      simp only [RItem.ks, Prod.mk.injEq] at e
      omega
    · have : it ∈ r.allItems :=
        hall.subset (List.mem_append_right _ (hF.bigonItems.symm.subset (List.mem_append_left _ hit)))
      have := key_lt it this
      simp only [RItem.ks, Prod.mk.injEq] at e
      omega

/-- The keys and sides of the items of the record, by blocks: the other faces, the face beyond, the hanging trees of
the leaf, the near side of `U`. -/
theorem items_blocks_nodup (hI : StageInv K letters r) {U : Option (ℕ × ℕ × Bool)} (hF : LeafFaces r d U) :
    (((r.leafOther d).map RItem.ks ++ ((r.faceWith (r.graph.leafKi d)).2.1.flatten).map RItem.ks) ++
      (((r.leafInterval d).flatMap fun t => t.2.ritems).map RItem.ks ++ (leafNear U).map RItem.ks)).Nodup := by
  have hold := ((allItems_perm hI hF).map RItem.ks).nodup_iff.mp hI.keyed.1
  rw [List.map_append, List.map_append] at hold
  have hold' := (List.Perm.append_left _ (hF.bigonItems.map RItem.ks)).nodup_iff.mp hold
  rwa [List.map_append] at hold'

theorem ne_of_mem_append_nodup {α : Type} {A B : List α} (h : (A ++ B).Nodup) {x y : α} (hx : x ∈ A) (hy : y ∈ B) :
    x ≠ y := fun e => (List.nodup_append.mp h).2.2 x hx y hy e

/-- **An item after the move** is an item of the record that is no side of `U`, or the readout leaf of (B2). -/
theorem wlpStep_mem_allItems (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') {U : Option (ℕ × ℕ × Bool)}
    {cz : ℕ} {th : RForest} (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th))
    (hF : LeafFaces r d U) {it : RItem} (hit : it ∈ r'.allItems) :
    (it ∈ r.allItems ∧ ∀ k p inv, U = some (k, p, inv) → it.key = k → it.side = none) ∨
      it ∈ readoutItems (r.leafReadout lk d) := by
  have hnd := items_blocks_nodup hI hF
  have hall := (allItems_perm hI hF).symm
  have hp := (wlpStep_allItems_perm hI h hs hF).subset hit
  unfold Record.leafNew at hp
  simp only [List.mem_append] at hp
  -- the near and the far side of `U`
  have near_mem : ∀ k p inv, U = some (k, p, inv) → (⟨k, some false, p⟩ : RItem) ∈ leafNear U := by
    rintro k p inv rfl; simp [leafNear]
  have far_mem : ∀ k p inv, U = some (k, p, inv) →
      (⟨k, some true, p⟩ : RItem) ∈ (r.faceWith (r.graph.leafKi d)).2.1.flatten := by
    rintro k p inv rfl; exact hF.far_mem _ (by simp [leafFar])
  have side_cases : ∀ k p inv, U = some (k, p, inv) → it.key = k → ∀ b, it.side = some b →
      RItem.ks it = RItem.ks ⟨k, some b, p⟩ := by
    intro k p inv _ hk b hb; simp [RItem.ks, hk, hb]
  rcases hp with (hO | hY) | hT | hR
  · refine Or.inl ⟨hall.subset (List.mem_append_left _ (List.mem_append_left _ hO)), ?_⟩
    intro k p inv hU hk
    cases hb : it.side with
    | none => rfl
    | some b =>
      exfalso
      have e := side_cases k p inv hU hk b hb
      cases b
      · exact ne_of_mem_append_nodup hnd (List.mem_append_left _ (List.mem_map_of_mem hO))
          (List.mem_append_right _ (List.mem_map_of_mem (near_mem k p inv hU))) e
      · exact ne_of_mem_append_nodup (List.nodup_append.mp hnd).1 (List.mem_map_of_mem hO)
          (List.mem_map_of_mem (far_mem k p inv hU)) e
  · obtain ⟨hY', hns⟩ := mem_dropSide hY
    refine Or.inl ⟨hall.subset (List.mem_append_left _ (List.mem_append_right _ hY')), ?_⟩
    intro k p inv hU hk
    cases hb : it.side with
    | none => rfl
    | some b =>
      exfalso
      cases b
      · exact ne_of_mem_append_nodup hnd (List.mem_append_right _ (List.mem_map_of_mem hY'))
          (List.mem_append_right _ (List.mem_map_of_mem (near_mem k p inv hU))) (side_cases k p inv hU hk _ hb)
      · exact hns k p inv hU ⟨hk, hb⟩
  · refine Or.inl ⟨hall.subset (List.mem_append_right _ (hF.bigonItems.symm.subset (List.mem_append_left _ hT))), ?_⟩
    intro k p inv hU hk
    cases hb : it.side with
    | none => rfl
    | some b =>
      exfalso
      have e := side_cases k p inv hU hk b hb
      cases b
      · exact ne_of_mem_append_nodup (List.nodup_append.mp hnd).2.1 (List.mem_map_of_mem hT)
          (List.mem_map_of_mem (near_mem k p inv hU)) e
      · exact (ne_of_mem_append_nodup hnd (List.mem_append_right _ (List.mem_map_of_mem (far_mem k p inv hU)))
          (List.mem_append_left _ (List.mem_map_of_mem hT)) e.symm)
  · exact Or.inr hR

/-! ## The keys of the crossings and readout leaves after the move -/

theorem hubAfter_crossingKeys (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) :
    (hubAfter ro th).crossingKeys = th.crossingKeys := by
  rcases hubAfter_cases ro th with ⟨key, k, p, -, rfl, e⟩ | ⟨key, k, p, -, e⟩ | ⟨-, t, rfl, e⟩ | ⟨-, e⟩
  · rw [e]; simp [RTree.crossingKeys, RForest.crossingKeys]
  · rw [e]; simp [RTree.crossingKeys, RForest.crossingKeys]
  · rw [e]; simp [RForest.crossingKeys]
  · rw [e]; simp [RTree.crossingKeys]

theorem hubAfter_readoutKeys (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) :
    (hubAfter ro th).readoutKeys = (match ro with | some (key, _, _) => [key] | none => []) ++ th.readoutKeys := by
  rcases hubAfter_cases ro th with ⟨key, k, p, rfl, rfl, e⟩ | ⟨key, k, p, rfl, e⟩ | ⟨rfl, t, rfl, e⟩ | ⟨rfl, e⟩
  · rw [e]; simp [RTree.readoutKeys, RForest.readoutKeys]
  · rw [e]; simp [RTree.readoutKeys, RForest.readoutKeys]
  · rw [e]; simp [RForest.readoutKeys]
  · rw [e]; simp [RTree.readoutKeys]

theorem hubAfter_ritems (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) :
    (hubAfter ro th).ritems = readoutItems ro ++ th.ritems := by
  rcases hubAfter_cases ro th with ⟨key, k, p, rfl, rfl, e⟩ | ⟨key, k, p, rfl, e⟩ | ⟨rfl, t, rfl, e⟩ | ⟨rfl, e⟩
  · rw [e]; simp [RTree.ritems, RForest.ritems, readoutItems]
  · rw [e]; simp [RTree.ritems, RForest.ritems, readoutItems]
  · rw [e]; simp [RForest.ritems, readoutItems]
  · rw [e]; simp [RTree.ritems, readoutItems]


theorem hubSplit_keys_items {t : RTree} {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (h : hubSplit t = some (U, cz, th)) :
    t.crossingKeys = leafUKey U ++ th.crossingKeys ∧
      t.readoutKeys = th.readoutKeys ∧ t.ritems = leafNear U ++ leafFar U ++ th.ritems :=
  ⟨(leafHub_rest h).2.2.2.2.2.1, (leafHub_rest h).2.2.2.2.2.2.1, (leafHub_rest h).2.2.2.2.2.2.2.1⟩

theorem Record.crossingKeys_eq (r : Record) : r.crossingKeys = r.rtrees.flatMap RTree.crossingKeys := rfl
theorem Record.readoutKeys_eq (r : Record) : r.readoutKeys = r.rtrees.flatMap RTree.readoutKeys := rfl

/-- The shape facts on the trees that the move reads. -/
structure LeafTrees (r : Record) (d : ℕ) : Prop where
  fromMap : r.graph.FromMap
  dart : d < r.graph.count
  leafL : r.graph.L d ≠ d
  vertexKeys : (r.vertexTrees.map Prod.fst).Nodup
  leafTree : (d, r.vertexTreeAt d) ∈ r.vertexTrees
  noStretch : ∀ s ∈ r.stretches, s.1 ≠ d ∧ s.1 ≠ r.graph.leafR₂ d
  keepBefore : r.graph.leafKeep d (r.graph.R (r.graph.leafKi d)) = true ∧
    r.graph.shadedAt (r.graph.R (r.graph.leafKi d)) = true

theorem LeafTrees.perm (hT : LeafTrees r d) (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r')
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) :
    r.rtrees.Perm (r.vertexTreeAt (r.graph.leafR₂ d) ::
      ((r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd ++
        (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd))) :=
  wlpStep_rtrees_perm hI h hT.fromMap hT.dart hT.leafL hT.vertexKeys hT.leafTree hT.noStretch hT.keepBefore.1
    hT.keepBefore.2 hs

/-- **The items after the move are keyed.** -/
theorem wlpStep_itemsKeyed (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hT : LeafTrees r d)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U) :
    r'.ItemsKeyed := by
  refine ⟨wlpStep_items_nodup hI h hs hF, fun it hit => ?_⟩
  have hp := hT.perm hI h hs
  obtain ⟨hck, hrk, -⟩ := hubSplit_keys_items hs
  have ck' : r'.crossingKeys = th.crossingKeys ++ (((r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd ++
        (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.crossingKeys) := by
    rw [Record.crossingKeys_eq, wlpStep_rtrees h hs, List.flatMap_cons, hubAfter_crossingKeys]
  have rk' : r'.readoutKeys = (match r.leafReadout lk d with | some (key, _, _) => [key] | none => []) ++
      th.readoutKeys ++ (((r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ d, d])).map Prod.snd ++
        (r.leafStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.readoutKeys) := by
    rw [Record.readoutKeys_eq, wlpStep_rtrees h hs, List.flatMap_cons, hubAfter_readoutKeys]
  have ck := (hp.flatMap_right RTree.crossingKeys).subset
  have rk := (hp.flatMap_right RTree.readoutKeys).subset
  rw [← Record.crossingKeys_eq, List.flatMap_cons, hck] at ck
  rw [← Record.readoutKeys_eq, List.flatMap_cons, hrk] at rk
  rcases wlpStep_mem_allItems hI h hs hF hit with ⟨hold, hnU⟩ | hR
  · obtain ⟨h₁, h₂⟩ := hI.keyed.2 it hold
    refine ⟨fun hside => ?_, fun hside => ?_⟩
    · have hm := ck (h₁ hside)
      rw [ck']
      simp only [List.mem_append] at hm ⊢
      rcases hm with (hm | hm) | hm
      · exfalso
        rcases U with _ | ⟨k, p, inv⟩
        · simp [leafUKey] at hm
        · simp only [leafUKey, List.mem_singleton] at hm
          have := hnU k p inv rfl hm
          rw [this] at hside; simp at hside
      · exact Or.inl hm
      · exact Or.inr hm
    · have hm := rk (h₂ hside)
      rw [rk']
      simp only [List.mem_append] at hm ⊢
      tauto
  · obtain ⟨hk, hsd⟩ := readoutItems_leafReadout lk r d it hR
    refine ⟨fun hside => by rw [hsd] at hside; simp at hside, fun _ => ?_⟩
    rw [rk', hk]
    unfold Record.leafReadout at hR ⊢
    cases hx : lk.readout r d with
    | none => simp [hx, readoutItems] at hR
    | some x => simp

/-- **Every item after the move is an item of a tree.** -/
theorem wlpStep_itemsOfTrees (hI : StageInv K letters r) (h : wlpStep ops lk r d = some r') (hT : LeafTrees r d)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ d)) = some (U, cz, th)) (hF : LeafFaces r d U) :
    ∀ it ∈ r'.allItems, it ∈ r'.rtrees.flatMap RTree.ritems := by
  intro it hit
  have hp := hT.perm hI h hs
  obtain ⟨-, -, hri⟩ := hubSplit_keys_items hs
  rw [wlpStep_rtrees h hs, List.flatMap_cons, hubAfter_ritems]
  rcases wlpStep_mem_allItems hI h hs hF hit with ⟨hold, hnU⟩ | hR
  · have hm := (hp.flatMap_right RTree.ritems).subset (hI.itemsOfTrees it hold)
    rw [List.flatMap_cons, hri] at hm
    simp only [List.mem_append] at hm ⊢
    rcases hm with ((hm | hm) | hm) | hm
    · exfalso
      rcases U with _ | ⟨k, p, inv⟩
      · simp [leafNear] at hm
      · simp only [leafNear, List.mem_singleton] at hm
        subst hm
        exact absurd (hnU k p inv rfl rfl) (by simp)
    · exfalso
      rcases U with _ | ⟨k, p, inv⟩
      · simp [leafFar] at hm
      · simp only [leafFar, List.mem_singleton] at hm
        subst hm
        exact absurd (hnU k p inv rfl rfl) (by simp)
    · exact Or.inl (Or.inr hm)
    · exact Or.inr hm
  · exact List.mem_append_left _ (List.mem_append_left _ hR)

end SymPlGH.Paper.Section14Record
