module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeFaceCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeTransferParts

/-!
# The closed keys of the merge (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

The merge with the dead root closed (`Record.mergeCloseRoot`) closes at most two keys: the key `kP` of the crossing of
the deleted `P` (the first closing, `S = [⟨kP, far, p⟩]`) and, at a dead root, the key `kR` of the root crossing (the
second closing). The key of a dropped chain is that of `P` (`Record.mgPKey_of_gone`): the chain at `F i` is a bare
corner. So:

* every other key keeps its crossings, readout leaves and orientations (`Record.mergeCloseRoot_kept`);
* the closed keys name no crossing and no readout leaf after the merge (`Record.mergeCloseRoot_gone_items`), name
  crossings before it, and stand in the readings of the two merged faces only (`Record.mergeCloseRoot_gone_face`);
* the two closed keys are different (`Record.mergeCloseRoot_gone_ne`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The key of a dropped chain -/

section Chain

variable {r : Record} {i : ℕ} {vis : Bool}

/-- **The key of a dropped chain is the key of the crossing of the deleted `P`**: the chain at `F i` is a bare
corner. -/
theorem Record.mgPKey_of_gone (ht : MergeTreeShape r i vis) {κ : ℕ} (hg : r.MgGone i (r.mgRoot i vis) κ) :
    r.mgPKey i vis = some κ := by
  obtain ⟨v, hv, ⟨hvi, hk⟩ | ⟨-, hvF, hk⟩⟩ := hg
  · obtain ⟨w, hw, hwi, hX⟩ := Record.mgTreeX_mem ht.mem_i
    have e : v = w := eq_of_mem_of_fst_nodup ht.roots_nodup hv hw (by rw [hvi, hwi])
    subst e
    unfold Record.mgPKey; rw [hX]; exact hk
  · exfalso
    obtain ⟨body, rest, hb, hbody⟩ := ht.treeY v hv hvF
    rw [hb] at hk
    unfold RTree.pKey at hk
    rcases hbody with rfl | rfl <;> simp [RTree.bodyChainKey, RTree.chainKeyOf] at hk

/-- The key of the crossing of the deleted `P` is that of a dropped chain. -/
theorem Record.gone_of_mgPKey (ht : MergeTreeShape r i vis) {κ : ℕ} (h : r.mgPKey i vis = some κ) :
    r.MgGone i (r.mgRoot i vis) κ := by
  obtain ⟨w, hw, hwi, hX⟩ := Record.mgTreeX_mem ht.mem_i
  exact ⟨w, hw, .inl ⟨hwi, by rw [← hX]; exact h⟩⟩

/-- `S` is empty or one item. -/
theorem Record.mgS_cases (r : Record) (i : ℕ) (vis : Bool) : r.mgS i vis = [] ∨ ∃ s, r.mgS i vis = [s] := by
  unfold Record.mgS
  cases r.mgHasP i vis
  · exact .inl rfl
  · cases (r.mgEntry i).drop (r.mgN₀ i) with
    | nil => exact .inl rfl
    | cons a l => exact .inr ⟨a, rfl⟩

/-- **`S` is the far side of the crossing of the deleted `P`, exactly when there is one.** -/
theorem Record.mgS_of_mgPKey (hM : MergeContentShape r i vis) {κ : ℕ} (h : r.mgPKey i vis = some κ) :
    ∃ p, r.mgS i vis = [⟨κ, some true, p⟩] := by
  have hP : r.mgHasP i vis = true := by unfold Record.mgHasP; rw [h]; rfl
  rcases Record.mgS_cases r i vis with h0 | ⟨s, hs⟩
  · rw [hM.s_iff.mp h0] at hP; cases hP
  · obtain ⟨κ', p, hκ', rfl, -⟩ := hM.far s hs
    rw [h] at hκ'; cases hκ'
    exact ⟨p, hs⟩

end Chain

/-! ## The closed keys -/

section Gone

variable {r : Record} {i : ℕ} {vis : Bool}

/-- The key of the crossing of the deleted `P`. -/
def Record.mgKP (r : Record) (i : ℕ) (vis : Bool) : ℕ := (r.mgPKey i vis).getD 0

/-- The key of the root crossing. -/
def Record.mgKR (r : Record) (i : ℕ) (vis : Bool) : ℕ := ((r.mgRoot i vis).map Prod.fst).getD 0

/-- The node of the crossing of the deleted `P`. -/
def Record.mgPP (r : Record) (i : ℕ) (vis : Bool) : ℕ := ((r.mgS i vis).head?.map RItem.node).getD 0

/-- The node of the root crossing. -/
def Record.mgPR (r : Record) (i : ℕ) (vis : Bool) : ℕ := ((r.mgRoot i vis).map fun ρ => ρ.2.1).getD 0

/-- The root is dead. -/
def Record.MgDead (r : Record) (i : ℕ) (vis : Bool) : Prop :=
  ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0

variable {o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))}

/-- **The closed keys**: the key of a dropped chain and, at a dead root, the key of the root crossing. -/
theorem Record.mgGone_iff (hM : MergeContentShape r i vis) (ht : MergeTreeShape r i vis)
    (ho₃ : o₃ = none ↔ r.mgS i vis = [])
    (ho₆ : o₆ = none ↔ ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0)
    (κ : ℕ) :
    mgGone o₃ o₆ (r.mgKP i vis) (r.mgKR i vis) κ ↔
      r.MgGone i (r.mgRoot i vis) κ ∨ ∃ ρ, r.mgRoot i vis = some ρ ∧
        ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0 ∧ κ = ρ.1 := by
  constructor
  · rintro (⟨⟨t, ht3⟩, rfl⟩ | ⟨⟨t, ht6⟩, rfl⟩)
    · left
      rcases Record.mgS_cases r i vis with h0 | ⟨s, hs⟩
      · rw [← ho₃] at h0; rw [h0] at ht3; cases ht3
      · obtain ⟨κ', p, hκ', -, -⟩ := hM.far s hs
        have e : r.mgKP i vis = κ' := by unfold Record.mgKP; rw [hκ']; rfl
        rw [e]; exact Record.gone_of_mgPKey ht hκ'
    · right
      by_contra hn
      have : o₆ = none := ho₆.mpr fun ρ hρ hd => hn ⟨ρ, hρ, by omega, by unfold Record.mgKR; rw [hρ]; rfl⟩
      rw [this] at ht6; cases ht6
  · rintro (hg | ⟨ρ, hρ, hd, rfl⟩)
    · left
      have hκ := Record.mgPKey_of_gone ht hg
      obtain ⟨p, hs⟩ := Record.mgS_of_mgPKey hM hκ
      refine ⟨?_, by unfold Record.mgKP; rw [hκ]; rfl⟩
      cases h3 : o₃ with
      | none => rw [ho₃.mp h3] at hs; cases hs
      | some t => exact ⟨t, rfl⟩
    · right
      refine ⟨?_, by unfold Record.mgKR; rw [hρ]; rfl⟩
      cases h6 : o₆ with
      | none => exact absurd hd (ho₆.mp h6 ρ hρ)
      | some t => exact ⟨t, rfl⟩

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
  (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
  (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hsh : MergeContentShape r i vis)
  (ht : MergeTreeShape r i vis)
include hK hdim PL M hbl hS hF hsh ht

/-- The tree of the vertex of the dead root after the merge keeps only the key of the root crossing. -/
theorem Record.mergeOp_dead_keys {ρ : ℕ × ℕ × Bool} (hρ : r.mgRoot i vis = some ρ)
    (hd : ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0) :
    (∀ w ∈ (r.mergeOp i vis ops).vertexTrees, w.1 = rankBelow (ubKeep r.graph i) (r.graph.mgKz i) →
      ∀ k ∈ w.2.keys, k = ρ.1) ∧
    (∃ w ∈ (r.mergeOp i vis ops).vertexTrees, w.1 = rankBelow (ubKeep r.graph i) (r.graph.mgKz i) ∧
      ρ.1 ∈ w.2.keys) := by
  obtain ⟨hvm, hvt⟩ := Record.mergeOp_vertex_kz hK hdim PL ops M hbl hS hF hsh ht
  have hkeys : ((r.mgTreeX i).dropAt (r.mgRoot i vis).isSome (r.mgKzN i)).keys = [ρ.1] := by
    rw [hρ]; exact (ht.dead ρ hρ hd).1
  refine ⟨fun w hw hw1 k hk' => ?_, ⟨_, hvm, rfl, by rw [hkeys]; exact List.mem_singleton_self _⟩⟩
  rw [hvt w hw hw1, hkeys] at hk'
  exact List.mem_singleton.mp hk'

/-- **Every key other than the closed ones keeps its side letters after the merge with the dead root closed**,
against the record before the merge with the program after it. -/
theorem Record.mergeCloseRoot_kept {κ : ℕ} (hg : ¬ r.MgGone i (r.mgRoot i vis) κ)
    (hne : ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0 → κ ≠ ρ.1) :
    Record.SideAgree ({ r with program := (r.mergeCloseRoot ops i vis).program } : Record)
      (r.mergeCloseRoot ops i vis) κ := by
  have hk : (r.trees.flatMap RTree.keys).Nodup := hS.keysNodup
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    have hZ := Record.mergeCloseRoot_dead r ops i vis hρ hd
    obtain ⟨hvk, -⟩ := Record.mergeOp_dead_keys hK hdim PL ops M hbl hS hF hsh ht hρ hd
    have hkM : ((r.mergeOp i vis ops).trees.flatMap RTree.keys).Nodup :=
      (Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hF hsh ht).2.2.1
    rw [hZ]
    exact Record.SideAgree.trans_trees (sideAgree_mergeOp K ops r i vis ht.dropped hk hg)
      (sideAgree_rootCloseOp (r.mergeOp i vis ops) _ _ _ (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) hvk hkM
        (hne ρ hρ hd)) rfl rfl rfl
  · have hl := Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [hl]
    exact sideAgree_mergeOp K ops r i vis ht.dropped hk hg

/-- **The closed keys name no crossing and no readout leaf after the merge with the dead root closed.** -/
theorem Record.mergeCloseRoot_gone_items {κ : ℕ}
    (hg : r.MgGone i (r.mgRoot i vis) κ ∨ ∃ ρ, r.mgRoot i vis = some ρ ∧
      ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0 ∧ κ = ρ.1) :
    (∀ p, (κ, p) ∉ Record.crossingItems (r.mergeCloseRoot ops i vis)) ∧
      ∀ p d, (κ, p, d) ∉ Record.readoutItems (r.mergeCloseRoot ops i vis) := by
  have hk : (r.trees.flatMap RTree.keys).Nodup := hS.keysNodup
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    obtain ⟨fi, pos, hZ⟩ : ∃ fi pos, r.mergeCloseRoot ops i vis = (r.mergeOp i vis ops).rootCloseOp fi pos
        (rankBelow (ubKeep r.graph i) (r.graph.mgKz i)) (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) :=
      ⟨_, _, Record.mergeCloseRoot_dead r ops i vis hρ hd⟩
    obtain ⟨hvk, hκv⟩ := Record.mergeOp_dead_keys hK hdim PL ops M hbl hS hF hsh ht hρ hd
    have hkM : ((r.mergeOp i vis ops).trees.flatMap RTree.keys).Nodup :=
      (Record.mergeOp_stageTrees hK hdim PL ops M hbl hS hF hsh ht).2.2.1
    rw [hZ]
    rcases hg with hg | ⟨ρ', hρ', -, rfl⟩
    · obtain ⟨g1, g2⟩ := mergeOp_gone_items K ops r i vis ht.dropped hk hg
      exact ⟨fun p hp => g1 p (crossingItems_rootCloseOp_sub (r.mergeOp i vis ops) _ _ _
          (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) hvk hp),
        fun p d hp => g2 p d (readoutItems_rootCloseOp_sub (r.mergeOp i vis ops) _ _ _
          (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) hvk hp)⟩
    · rw [hρ] at hρ'; cases hρ'
      have habs := rootClose_gone_absent (r.mergeOp i vis ops) fi pos _
        (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) hkM hκv
      refine ⟨fun p hp => habs ?_, fun p d hp => habs ?_⟩
      · obtain ⟨t, ht', hx⟩ := List.mem_flatMap.mp hp
        exact List.mem_flatMap.mpr ⟨t, ht', RTree.crossingsKN_keys t _ hx⟩
      · obtain ⟨t, ht', hx⟩ := List.mem_flatMap.mp hp
        exact List.mem_flatMap.mpr ⟨t, ht', RTree.readoutsKND_keys t _ hx⟩
  · have hl := Record.mergeCloseRoot_live r ops i vis fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [hl]
    rcases hg with hg | ⟨ρ, hρ, hd, -⟩
    · exact mergeOp_gone_items K ops r i vis ht.dropped hk hg
    · exact absurd ⟨ρ, hρ, hd⟩ hdead

omit hK hdim PL M hbl hF hS hsh in
/-- **The root crossing is a crossing before the merge.** -/
theorem Record.mgRoot_crossing {ρ : ℕ × ℕ × Bool} (hρ : r.mgRoot i vis = some ρ) :
    (ρ.1, ρ.2.1) ∈ Record.crossingItems r := by
  obtain ⟨w, hw, hwi, -⟩ := Record.mgTreeX_mem ht.mem_i
  obtain ⟨body, -, -, hw2, -, -⟩ := ht.treeX w hw hwi
  rw [hρ] at hw2
  refine List.mem_flatMap.mpr ⟨w.2, List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩), ?_⟩
  rw [hw2]; simp [wrapRoot, RTree.crossingsKN]

omit hK hdim PL M hbl hF ht in
/-- **The crossing of the deleted `P` is a crossing before the merge.** -/
theorem Record.mgP_crossing {s : RItem} (hs : r.mgS i vis = [s]) : (s.key, s.node) ∈ Record.crossingItems r := by
  obtain ⟨κ, p, -, -, rfl, -, -, hc⟩ := mg_far_shape K hS hsh hs
  exact hc

omit hK hdim PL M hbl hF in
/-- **The closed keys name crossings before the merge.** -/
theorem Record.mgGone_crossing (ho₃ : o₃ = none ↔ r.mgS i vis = [])
    (ho₆ : o₆ = none ↔ ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0) :
    (∀ t, o₃ = some t → (r.mgKP i vis, r.mgPP i vis) ∈ Record.crossingItems r) ∧
      (∀ t, o₆ = some t → (r.mgKR i vis, r.mgPR i vis) ∈ Record.crossingItems r) := by
  refine ⟨fun t h3 => ?_, fun t h6 => ?_⟩
  · rcases Record.mgS_cases r i vis with h0 | ⟨s, hs⟩
    · rw [← ho₃] at h0; rw [h0] at h3; cases h3
    · obtain ⟨κ, p, hκ, rfl, -⟩ := hsh.far s hs
      have e1 : r.mgKP i vis = κ := by unfold Record.mgKP; rw [hκ]; rfl
      have e2 : r.mgPP i vis = p := by unfold Record.mgPP; rw [hs]; rfl
      rw [e1, e2]
      exact Record.mgP_crossing hS hsh hs
  · cases hρ : r.mgRoot i vis with
    | none =>
      have : o₆ = none := ho₆.mpr fun ρ h => by rw [hρ] at h; cases h
      rw [this] at h6; cases h6
    | some ρ =>
      have e1 : r.mgKR i vis = ρ.1 := by unfold Record.mgKR; rw [hρ]; rfl
      have e2 : r.mgPR i vis = ρ.2.1 := by unfold Record.mgPR; rw [hρ]; rfl
      rw [e1, e2]
      exact Record.mgRoot_crossing ht hρ

omit hK hdim PL M hbl hF in
/-- **The two closed keys are different**: the far sides of both stand in the reading of the face beyond. -/
theorem Record.mergeCloseRoot_gone_ne (ho₃ : o₃ = none ↔ r.mgS i vis = [])
    (ho₆ : o₆ = none ↔ ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0) :
    ∀ t t', o₃ = some t → o₆ = some t' → r.mgKP i vis ≠ r.mgKR i vis := by
  intro t t' h3 h6 he
  rcases Record.mgS_cases r i vis with h0 | ⟨s, hs⟩
  · rw [← ho₃] at h0; rw [h0] at h3; cases h3
  obtain ⟨κ, p, hκ, rfl, -⟩ := hsh.far s hs
  have hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0 := by
    by_contra hn
    have : o₆ = none := ho₆.mpr fun ρ hρ hd => hn ⟨ρ, hρ, by omega⟩
    rw [this] at h6; cases h6
  obtain ⟨ρ, hρ, hd⟩ := hdead
  have e1 : r.mgKP i vis = κ := by unfold Record.mgKP; rw [hκ]; rfl
  have e2 : r.mgKR i vis = ρ.1 := by unfold Record.mgKR; rw [hρ]; rfl
  rw [e1, e2] at he
  subst he
  have hhead := (ht.dead ρ hρ hd).2
  obtain ⟨V', hV⟩ : ∃ V', r.mgV i vis = (RItem.mk ρ.1 (some true) ρ.2.1) :: V' := by
    cases h : r.mgV i vis with
    | nil => rw [h] at hhead; simp at hhead
    | cons a V' => rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨V', by rw [hhead]⟩
  have hnd := reading_keys_nodup K hS hsh.fB_lt
  rw [show r.faces.getD (r.faceIdx (r.graph.mgKz i)) ([], [], 0) = r.mgFB i from rfl, Record.faceReading_mgFB r i vis,
    hs, hV] at hnd
  simp only [List.map_append, List.map_cons, List.append_assoc, List.singleton_append] at hnd
  have := (List.nodup_middle.mp hnd)
  rw [List.nodup_cons] at this
  exact this.1 (List.mem_append_right _ (List.mem_cons_self))

omit hK hdim PL M hbl hF in
/-- **The closed keys stand in the readings of the two merged faces only.** -/
theorem Record.mergeCloseRoot_gone_face {κ : ℕ}
    (hg : r.MgGone i (r.mgRoot i vis) κ ∨ ∃ ρ, r.mgRoot i vis = some ρ ∧
      ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0 ∧ κ = ρ.1)
    {s : Record} (hsr : s.faces = r.faces) {f j c k : ℕ} (hf : f < r.faces.length)
    (h : (Record.itemSlots Cat s (Record.faceReading (r.faces.getD f ([], [], 0))))[j]? = some (κ, c, k)) :
    f = r.faceIdx (r.graph.mgKz i) ∨ f = r.faceIdx i := by
  obtain ⟨l₁, it, l₂, hl, hk1, hk2, -, -⟩ := itemSlots_getElem?_split Cat s _ h
  simp only at hk1
  have hitR : it ∈ Record.faceReading (r.faces.getD f ([], [], 0)) := by rw [hl]; simp
  have hitA : it ∈ r.allItems := mem_allItems_of_faceReading hitR
  -- an item with the key of a crossing of the face beyond or the disk, of the same side, is in that face
  have hat : ∀ {F : ℕ} (x : RItem), F < r.faces.length → x ∈ Record.faceReading (r.faces.getD F ([], [], 0)) →
      x.key = κ → x.side = it.side → f = F := by
    intro F x hF hx hxk hxs
    by_contra hfF
    exact reading_keys_disjoint K hS hf hF hfF hitR hx (by rw [hk1, hxk, hxs])
  -- the key names a crossing before the merge
  have hcr : ∃ p, (κ, p) ∈ Record.crossingItems r := by
    rcases hg with hg | ⟨ρ, hρ, -, rfl⟩
    · obtain ⟨p, hs⟩ := Record.mgS_of_mgPKey hsh (Record.mgPKey_of_gone ht hg)
      exact ⟨p, Record.mgP_crossing hS hsh hs⟩
    · exact ⟨_, Record.mgRoot_crossing ht hρ⟩
  have hB : ∀ x ∈ r.mgU i ++ r.mgS i vis ++ r.mgV i vis,
      x ∈ Record.faceReading (r.faces.getD (r.faceIdx (r.graph.mgKz i)) ([], [], 0)) := by
    intro x hx
    rw [show r.faces.getD (r.faceIdx (r.graph.mgKz i)) ([], [], 0) = r.mgFB i from rfl, Record.faceReading_mgFB r i vis]
    exact hx
  cases hside : it.side with
  | none =>
    exfalso
    obtain ⟨p, hp⟩ := hcr
    have hro := (hS.keyed.2 it hitA).2 hside
    rw [hk1] at hro
    obtain ⟨t, htt, hkt⟩ := List.mem_flatMap.mp hro
    rw [← RTree.readoutKeys_map] at hkt
    obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hkt
    exact cross_read_disjoint hS.keysNodup hp
      (show (κ, x.2.1, x.2.2) ∈ Record.readoutItems r from List.mem_flatMap.mpr ⟨t, htt, by rw [← hx1]; exact hx⟩)
  | some b =>
    rcases hg with hg | ⟨ρ, hρ, hd, rfl⟩
    · obtain ⟨p, hs⟩ := Record.mgS_of_mgPKey hsh (Record.mgPKey_of_gone ht hg)
      obtain ⟨κ', p', post, -, he, hrd, -, -⟩ := mg_far_shape K hS hsh hs
      cases he
      cases b with
      | true => exact .inl (hat ⟨κ, some true, p⟩ hsh.fB_lt (hB _ (by rw [hs]; simp)) rfl hside.symm)
      | false =>
        refine .inr (hat ⟨κ, some false, p⟩ hsh.fD_lt ?_ rfl hside.symm)
        rw [show r.faces.getD (r.faceIdx i) ([], [], 0) = r.mgFD i from rfl, hrd]; simp
    · cases b with
      | true =>
        have hhead := (ht.dead ρ hρ hd).2
        obtain ⟨V', hV⟩ : ∃ V', r.mgV i vis = (RItem.mk ρ.1 (some true) ρ.2.1) :: V' := by
          cases h : r.mgV i vis with
          | nil => rw [h] at hhead; simp at hhead
          | cons a V' =>
            rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨V', by rw [hhead]⟩
        exact .inl (hat ⟨ρ.1, some true, ρ.2.1⟩ hsh.fB_lt (hB _ (by rw [hV]; simp)) rfl hside.symm)
      | false =>
        refine .inr (hat ⟨ρ.1, some false, ρ.2.1⟩ hsh.fD_lt ?_ rfl hside.symm)
        have hroot : (⟨ρ.1, some false, ρ.2.1⟩ : RItem) ∈ rootItems (r.mgRoot i vis) := by rw [hρ]; simp [rootItems]
        rw [show r.faces.getD (r.faceIdx i) ([], [], 0) = r.mgFD i from rfl]
        rcases Record.mgS_cases r i vis with h0 | ⟨s, hs⟩
        · rw [hsh.bare h0]; exact hroot
        · obtain ⟨κ', p', post, -, -, hrd, hperm, -⟩ := mg_far_shape K hS hsh hs
          rw [hrd]
          have hm := hperm.symm.subset hroot
          rcases List.mem_append.mp hm with h1 | h1
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1)

end Gone

end SymPlGH.Paper.Section14Record
