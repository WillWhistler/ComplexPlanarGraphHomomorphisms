module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedLetters
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxItemsNamed
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncups
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRenode
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivKeyed

/-!
# The runs of the shaded doubled leaf: the items of the box face with the cups absorbed (proof of Lemma 14.23)

Every item of the reading of `W` before the box names a crossing or a readout leaf of the record before the box by
its key and its node (`Record.slPreRead_namedN`). A crossing or readout leaf of the record before the box whose key
is no key of the closed tree of the leaf is one of the record with the cups of `W` absorbed
(`Record.slUncupped_cross_of`, `Record.slUncupped_read_of`). So the items `C_r` that the box face reads name
crossings and readout leaves there, and so do the far sides of the fresh crossings of `V`
(`Record.slUncupped_hItems`); the crossings and readout leaves have one node for each key (`Record.slUncupped_hnode`);
the box face reads each side at one interval (`Record.slUncupped_hkeyed`); and the far sides of the fresh crossings
read the ports of `V` backwards, against their passages (`Record.slUncupped_hVfar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem mem_set_or_ex {α : Type} {L : List α} {i : ℕ} {a b v : α} (h : v ∈ L.set i a) : v = a ∨ v ∈ L.set i b := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  by_cases hji : j = i
  · subst hji; left; simp [List.getElem_set]
  · right
    simp only [List.length_set] at hj
    refine List.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩
    simp [List.getElem_set, Ne.symm hji]

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **An item names a crossing or a readout leaf by its key and its node.** -/
def ItemNamedN (s : Record) (it : RItem) : Prop :=
  (∃ b, it.side = some b ∧ (it.key, it.node) ∈ Record.crossingItems s) ∨
    (it.side = none ∧ ∃ e, (it.key, it.node, e) ∈ Record.readoutItems s)

section Named

variable {r : Record} (R : Record) {d : ℕ}

theorem slPreBox_namedN_old (hI : RunInv K r) (h : SLShape r d) {it : RItem}
    (hit : it ∈ r.trees.flatMap RTree.ritems) :
    ItemNamedN (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
  have rI := Record.slRr_rerootItems hI h R
  obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp hit
  obtain ⟨hc, hr⟩ := RTree.ritems_kn t it hti
  rw [ItemNamedN, relabel_key_rerootKey, relabel_node]
  cases hs : it.side with
  | none =>
    obtain ⟨e, he⟩ := hr hs
    have hR : (it.key, it.node, e) ∈ Record.readoutItems (r.slR R) := List.mem_flatMap.mpr ⟨t, ht, he⟩
    refine .inr ⟨?_, e, slRr_read_sub ops R (rI.read_of hR)⟩
    unfold relabel; split <;> simp [hs]
  | some b =>
    have hC : (it.key, it.node) ∈ Record.crossingItems (r.slR R) := List.mem_flatMap.mpr ⟨t, ht, hc b hs⟩
    have hsd : ∃ b', (relabel r.sbKeyBound (r.sbRrKeys d) it).side = some b' := by
      unfold relabel; split <;> simp [hs]
    obtain ⟨b', hb'⟩ := hsd
    exact .inl ⟨b', hb', slRr_cross_sub ops R (rI.cross_of hC)⟩

theorem slPreBox_namedN_new (h : SLShape r d) {it : RItem} {c : Bool} (hs : it.side = some c)
    (hm : (0, RTree.crossing it.key it.node true (.equality .nil)) ∈ r.sbNewCross d) (hk : r.sbKeyBound ≤ it.key) :
    ItemNamedN (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
  rw [relabel_of_ge h hk]
  exact .inl ⟨c, hs, newCross_cross_mem ops R hm⟩

/-- **The items of the reading of `W` before the box name crossings or readout leaves by key and node.** -/
theorem slPreRead_namedN (hI : RunInv K r) (h : SLShape r d)
    (hseg : ∀ it ∈ r.slSegU d ++ r.slSegR d ++ r.slRho d, it ∈ r.allItems) :
    ∀ it ∈ r.slPreRead d, ItemNamedN (r.slPreBox ops R d) it := by
  have hold : ∀ it ∈ r.slSegU d ++ r.slSegR d ++ r.slRho d,
      ItemNamedN (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := fun it hit =>
    slPreBox_namedN_old ops R hI h (hI.itemsOfTrees it (hseg it hit))
  have hL : (r.sbLeftKeys d).length = (r.sbParts d).sL.1.length := by simp [Record.sbLeftKeys]
  have hLk : ∀ κ ∈ r.sbLeftKeys d, r.sbKeyBound ≤ κ := by
    intro κ hκ; unfold Record.sbLeftKeys at hκ
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hκ; omega
  have hcrossNew : ∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈
      sbStretchCross (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 →
      (0, RTree.crossing κ p true (.equality .nil)) ∈ r.sbNewCross d ∧ r.sbKeyBound ≤ κ := by
    intro κ p hm
    refine ⟨by rw [sbNewCross_eq]; exact List.mem_append_right _ hm, ?_⟩
    obtain ⟨κ', hκ', p', e⟩ := sbStretchCross_keys _ _ _ hL _ hm
    simp only [Prod.mk.injEq, RTree.crossing.injEq] at e
    rw [e.2.1]; exact hLk κ' hκ'
  have hside : ∀ c, ∀ it ∈ r.sbSide2b d c,
      ItemNamedN (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
    intro c it hit
    unfold sbSide2b at hit
    cases hs : (r.sbParts d).sI.1 with
    | none => rw [hs] at hit; simp at hit
    | some p =>
      rw [hs, List.mem_singleton] at hit; subst hit
      refine slPreBox_namedN_new ops R h (c := c) rfl ?_ (by simp only; omega)
      rw [sbNewCross_eq]; refine List.mem_append_left _ ?_
      simp [crossTreeOf, hs]
  have hjiTree : ∀ f ∈ r.sbJI d, ∀ it ∈ f.2.ritems, it ∈ r.trees.flatMap RTree.ritems := fun f hf it hit =>
    List.mem_flatMap.mpr ⟨f.2, r.sb_JI_trees d hf, hit⟩
  have hP : ∀ it ∈ r.slPreP d, ItemNamedN (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
    intro it hit
    unfold slPreP at hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact hside false it hit
      · unfold sbLeftItems at hit
        obtain ⟨f, hf, hi⟩ := List.mem_flatMap.mp hit
        exact slPreBox_namedN_old ops R hI h (hjiTree f (List.mem_filter.mp hf).1 it hi)
    · obtain ⟨c, hc, hm⟩ := sbStretchFar_items _ _ _ it hit
      obtain ⟨hm', hk⟩ := hcrossNew _ _ hm
      exact slPreBox_namedN_new ops R h hc hm' hk
  have hQ : ∀ it ∈ r.slPreQ d, ItemNamedN (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) it) := by
    intro it hit
    unfold slPreQ at hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases sbStretchNear_items _ _ _ it hit with ⟨f, hf, hi⟩ | ⟨c, hc, hm⟩
      · exact slPreBox_namedN_old ops R hI h (hjiTree f hf it hi)
      · obtain ⟨hm', hk⟩ := hcrossNew _ _ hm
        exact slPreBox_namedN_new ops R h hc hm' hk
    · exact hside true it hit
  intro it hit
  unfold slPreRead at hit
  obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
  simp only [List.mem_append] at hit₀
  have hseg' : ∀ x, x ∈ r.slSegU d ∨ x ∈ r.slSegR d ∨ x ∈ r.slRho d →
      ItemNamedN (r.slPreBox ops R d) (relabel r.sbKeyBound (r.sbRrKeys d) x) := fun x hx =>
    hold x (by simp only [List.mem_append]; tauto)
  cases hsd : r.graph.slSide d <;> simp only [hsd, Bool.false_eq_true, ↓reduceIte] at hit₀ <;>
    rcases hit₀ with (((h1 | h1) | h1) | h1) | h1
  all_goals first
    | exact hseg' _ (.inl h1) | exact hseg' _ (.inr (.inl h1)) | exact hseg' _ (.inr (.inr h1))
    | exact hP _ h1 | exact hQ _ h1

end Named

section Uncupped

variable (r R : Record) (d N : ℕ)

/-- A tree of the record with the closed tree of the leaf as one tree is that tree or a tree beside the fresh
crossings. -/
theorem slTreeRec_tree_or {t : RTree} (ht : t ∈ (r.slTreeRec ops R d).trees) :
    t = r.slTu₀ d ∨ t ∈ (r.slTreeRec ops R d).boxBase (r.slVT d) := by
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨s, hs, g, hg, rfl⟩
  · change v ∈ (r.sbRrTrees d).set (r.slTuIdx d) (r.slTuRoot d, r.slTu₀ d) ++ r.slMidTrees d at hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases mem_set_or_ex (b := (r.slTuRoot d, RTree.equality .nil)) hv with rfl | hv
      · left; rfl
      · right; exact List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_append_left _ hv, rfl⟩)
    · right; exact List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_append_right _ hv, rfl⟩)
  · right; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨g, hg, rfl⟩⟩)

variable {r R d}

/-- **A crossing of the record before the box with a key outside the closed tree of the leaf is a crossing of the
record with the cups absorbed.** -/
theorem slUncupped_cross_of
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d) {κ p : ℕ}
    (h : (κ, p) ∈ Record.crossingItems (r.slPreBox ops R d)) (hκ : κ ∉ (r.slTu₀ d).keys) :
    (κ, p) ∈ Record.crossingItems (r.slUncupped ops scale R d N) := by
  have hpc := slTreeRec_perm ops r R d treeAdd_crossT hidx hdarts hE
  have h' : (κ, p) ∈ Record.crossingItems (r.slTreeRec ops R d) := by
    unfold Record.crossingItems at h ⊢
    rw [flatMap_crossingsKN_T] at h ⊢
    exact (hpc.map _).mem_iff.mpr h
  rw [slUncupped_eq_stage, boxStage_cross]
  left
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h'
  rcases slTreeRec_tree_or ops r R d ht with rfl | ht'
  · exact absurd (RTree.crossKey_mem _ _ hx) hκ
  · exact List.mem_flatMap.mpr ⟨t, ht', hx⟩

/-- **A readout leaf of the record before the box with a key outside the closed tree of the leaf is a readout leaf
of the record with the cups absorbed.** -/
theorem slUncupped_read_of
    (hidx : (r.sbRrTrees d)[r.slTuIdx d]? =
      some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2))
    (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d) {x : ℕ × ℕ × ℕ}
    (h : x ∈ Record.readoutItems (r.slPreBox ops R d)) (hκ : x.1 ∉ (r.slTu₀ d).keys) :
    x ∈ Record.readoutItems (r.slUncupped ops scale R d N) := by
  have hpr := slTreeRec_perm ops r R d treeAdd_readouts hidx hdarts hE
  have h' : x ∈ Record.readoutItems (r.slTreeRec ops R d) := hpr.mem_iff.mpr h
  rw [slUncupped_eq_stage, boxStage_read]
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h'
  rcases slTreeRec_tree_or ops r R d ht with rfl | ht'
  · exact absurd (RTree.readKey_mem _ _ hx) hκ
  · exact List.mem_flatMap.mpr ⟨t, ht', hx⟩

/-- **The fresh crossings of `V` are crossings of the record with the cups absorbed.** -/
theorem slUncupped_fresh_cross {j : ℕ} (hj : j < r.slNV₀ d) :
    (r.slBoxKf ops R d j, (tItem (r.slTu₀ d) j).node) ∈ Record.crossingItems (r.slUncupped ops scale R d N) := by
  rw [slUncupped_eq_stage, boxStage_cross]
  exact .inr ⟨j, List.mem_range.mpr hj, rfl, rfl⟩

/-- **The crossings and readout leaves of the record with the cups absorbed have one node for each key.** -/
theorem slUncupped_hnode (hkeys : ((r.slPreBox ops R d).trees.flatMap RTree.keys).Nodup) :
    ∀ κ p₁ p₂, ((κ, p₁) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₁, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) →
      ((κ, p₂) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₂, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) → p₁ = p₂ := by
  have hsplit : ∀ p, ((κ : ℕ) → (κ, p) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
      (∃ d', (κ, p, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) →
      ((κ, p) ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.crossingsKN ∨
        ∃ e, (κ, p, e) ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.readoutsKND) ∨
      ∃ j ∈ List.range (r.slNV₀ d), κ = r.slBoxKf ops R d j ∧ p = (tItem (r.slTu₀ d) j).node) := by
    intro p κ hκ
    rw [slUncupped_eq_stage] at hκ
    rcases hκ with hκ | ⟨e, he⟩
    · rcases (boxStage_cross _ _ _ _ _ _ _ _ _ _ _ _ κ p).mp hκ with h | h
      · exact .inl (.inl h)
      · exact .inr h
    · exact .inl (.inr ⟨e, (boxStage_read _ _ _ _ _ _ _ _ _ _ _ _ _).mp he⟩)
  have hlt : ∀ κ p, ((κ, p) ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.crossingsKN ∨
      ∃ e, (κ, p, e) ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.readoutsKND) →
      κ < (r.slPreBox ops R d).sbKeyBound := by
    intro κ p h
    rcases h with h | ⟨e, h⟩
    · exact slBase_cross_lt ops r R d h
    · exact slBase_read_lt ops r R d h
  intro κ p₁ p₂ h₁ h₂
  rcases hsplit p₁ κ h₁ with b₁ | ⟨j₁, -, hk₁, hp₁⟩ <;> rcases hsplit p₂ κ h₂ with b₂ | ⟨j₂, -, hk₂, hp₂⟩
  · exact slBase_keyNode ops r R d hkeys b₁ b₂
  · have := hlt κ p₁ b₁; have := slFreshKey_ge ops r R d j₂; omega
  · have := hlt κ p₂ b₂; have := slFreshKey_ge ops r R d j₁; omega
  · have : j₁ = j₂ := by simp only [slBoxKf] at hk₁ hk₂; omega
    subst this; rw [hp₁, hp₂]

end Uncupped

section Facts

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {r R : Record} {d N : ℕ}

/-- **The items `C_r` that the box face reads have keys outside the closed tree of the leaf.** -/
theorem slBoxCr_out (F : SLUncupFacts Cat K ops scale r R d N) : ∀ it ∈ r.slBoxCr d, it.key ∉ (r.slTu₀ d).keys := by
  classical
  have twin : ∀ {f : ℕ}, f < (r.slPreBox ops R d).faces.length → ∀ {it : RItem},
      it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)) →
      it.key ∈ (r.slTu₀ d).keys → ∃ it' ∈ (r.slTu₀ d).ritems, itemKC it' = itemKC it :=
    fun {_} hf {_} hit hκ => slTwin ops r R d F.hidx F.hdarts F.hE F.hkeys F.hitems hf hit hκ
  cases hs : r.graph.slSide d
  · have hp : (r.slPreRead d).Perm ((r.slTu₀ d).ritems ++ (r.slFL d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slNI d)) := by
      rw [F.htu, slPreRead_blocks_x r d hs]
      simp only [slTuG, hs, Bool.false_eq_true, ↓reduceIte]
      rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega
    have h := (slOut_W ops r R d F.hW F.hWF.keyed hp rfl twin).1
    intro it hit
    rw [slBoxCr_x r d hs] at hit
    exact h it (by simp only [List.mem_append] at hit ⊢; tauto)
  · have hp : (r.slPreRead d).Perm ((r.slTu₀ d).ritems ++ (r.slB2 d ++ r.slBoxSg d ++ r.slBoxM d ++ r.slLI d)) := by
      rw [F.htu, slPreRead_blocks_y r d hs]
      simp only [slTuG, hs, ↓reduceIte]
      rw [List.perm_iff_count]; intro a; simp only [List.count_append]; omega
    have h := (slOut_W ops r R d F.hW F.hWF.keyed hp rfl twin).1
    intro it hit
    rw [slBoxCr_y r d hs] at hit
    exact h it (by simp only [List.mem_append] at hit ⊢; tauto)

theorem slBoxCr_sub_preRead : ∀ it ∈ r.slBoxCr d, it ∈ r.slPreRead d := by
  intro it hit
  obtain ⟨l, hp, hs⟩ := slBox_rest_subperm r d
  exact hs.subset (hp.mem_iff.mpr (List.mem_append_right _ hit))

/-- **The items that the box face reads with the cups absorbed name its crossings and readout leaves by key and node,
on the program.** -/
theorem slUncupped_hItems (F : SLUncupFacts Cat K ops scale r R d N) (hI : RunInv K r) (h : SLShape r d)
    (hseg : ∀ it ∈ r.slSegU d ++ r.slSegR d ++ r.slRho d, it ∈ r.allItems)
    (hRP : (r.slProgram d).length ≤ R.program.length) :
    ∀ it ∈ r.slBoxCr d ++ r.slVFar ops R d, it.node < R.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∧ it.sideCode < 2) ∨
        (∃ d', (it.key, it.node, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N) ∧ it.sideCode = 2)) := by
  have hout := slBoxCr_out ops scale F
  have hB := slBlock_nodes hI d
  have htu : (r.slTu₀ d).NodesBelow (r.slProgram d).length := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]; exact Record.sl_slTx_below hI d
    · rw [Record.slTu₀_side_true r d hs]; exact Record.sl_slTy_below hI d
  have hlt : r.slTuIdx d < (r.sbRrTrees d).length := (List.getElem?_eq_some_iff.mp F.hidx).1
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · -- an item of `C_r`
    have hn : it.node < (r.slProgram d).length := by
      have hsub : r.slBoxCr d ⊆ (r.slSegR d ++ r.slRho d ++ r.sbSide2b d false ++ r.sbSide2b d true ++ r.slNearJ d ++
          r.slNearI d ++ r.slFarL d ++ r.sbLeftItems d).map (r.slRl d) := by
        intro y hy
        unfold slBoxCr at hy
        cases hs : r.graph.slSide d <;>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, List.map_append, List.mem_append] at hy ⊢ <;> tauto
      obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp (hsub hit)
      rw [slRl, relabel_node]; exact hB it₀ hit₀
    refine ⟨lt_of_lt_of_le hn hRP, ?_⟩
    rcases slPreRead_namedN ops R hI h hseg it (slBoxCr_sub_preRead it hit) with ⟨b, hb, hc⟩ | ⟨hb, e, he⟩
    · refine .inl ⟨slUncupped_cross_of ops scale N F.hidx F.hdarts F.hE hc (hout it hit), ?_⟩
      simp only [RItem.sideCode, hb]; cases b <;> decide
    · exact .inr ⟨e, slUncupped_read_of ops scale N F.hidx F.hdarts F.hE he (hout it hit), by
        simp [RItem.sideCode, hb, readSide]⟩
  · -- a far side of a fresh crossing
    rw [slVFar_eq] at hit
    obtain ⟨j, hj, rfl⟩ := mem_slFK ops r R d hit
    simp only [Nat.zero_add]
    have hj' : j < (r.slTu₀ d).ritems.length := lt_of_lt_of_le hj (slNV₀_le r d)
    have hm : tItem (r.slTu₀ d) j ∈ (r.slTu₀ d).ritems := by
      unfold tItem; rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'
    refine ⟨lt_of_lt_of_le (RTree.mem_ritems _ htu _ hm).2 hRP, .inl ⟨slUncupped_fresh_cross ops scale N hj, ?_⟩⟩
    simp [RItem.sideCode, farSide]

/-- **The box face with the cups absorbed reads each side at one interval.** -/
theorem slUncupped_hkeyed (F : SLUncupFacts Cat K ops scale r R d N) :
    ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (r.slUncupped ops scale R d N) r.faces.length)[j]? = some (κ, c, k) → j = b + k := by
  rw [readingSlots_eq_itemSlots, slUncupped_faceReading_box]
  refine itemSlots_keyed_nd _ _ ?_
  have hW' : Section14Record.faceOf r (r.graph.L d) < (r.slPreBox ops R d).faces.length := by
    rw [slPreBox_faces_length]; exact F.hW
  have hrd := faceReading_nodup_of_keyed F.hWF.keyed hW'
  rw [slPreBox_reading_W ops r R d F.hW] at hrd
  have hCr : ((r.slBoxCr d).map RItem.vacPair).Nodup := by
    obtain ⟨l, hp, hs⟩ := slBox_rest_subperm r d
    have h1 := (hp.map RItem.vacPair).nodup_iff.mp ((hs.map RItem.vacPair).nodup hrd)
    rw [List.map_append] at h1
    exact (List.nodup_append.mp h1).2.1
  have hlow : ∀ it ∈ r.slBoxCr d, it.key < (r.slPreBox ops R d).sbKeyBound := fun it hit => by
    have hr : it ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD (Section14Record.faceOf r (r.graph.L d))
        ([], [], 0)) := by rw [slPreBox_reading_W ops r R d F.hW]; exact slBoxCr_sub_preRead it hit
    exact slPreBox_item_lt ops r R d (mem_allItems_of_faceReading hr)
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨hCr, ?_, ?_⟩
  · rw [slVFar_eq]
    unfold slFK
    rw [List.map_map]
    refine List.Nodup.map (fun a b hab => ?_) (List.nodup_reverse.mpr List.nodup_range)
    simp [RItem.vacPair, slBoxKf] at hab; omega
  · intro x hx y hy hxy
    subst hxy
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    rw [slVFar_eq] at hy
    obtain ⟨it', hit', e⟩ := List.mem_map.mp hy
    obtain ⟨j, -, rfl⟩ := mem_slFK ops r R d hit'
    have h1 := hlow it hit
    have h2 := slFreshKey_ge ops r R d (0 + j)
    simp only [RItem.vacPair, Prod.mk.injEq] at e
    omega

theorem lookup_append_of_mem_ex {β : Type} : ∀ {L : List (ℕ × β)} (l : List (ℕ × β)) {k : ℕ} {b : β},
    (L.map Prod.fst).Nodup → (k, b) ∈ L → (L ++ l).lookup k = some b
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | (j, c) :: L, l, k, b, hnd, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with he | hm
    · cases he; simp [List.lookup]
    · have hkj : k ≠ j := fun e => hnd.1 (by subst e; exact List.mem_map.mpr ⟨(k, b), hm, rfl⟩)
      have hb : (k == j) = false := by simp [hkj]
      simp only [List.cons_append, List.lookup, hb]
      exact lookup_append_of_mem_ex l hnd.2 hm

theorem lookup_append_of_not_mem_ex {β : Type} : ∀ (L l : List (ℕ × β)) {k : ℕ}, (∀ x ∈ L, x.1 ≠ k) →
    (L ++ l).lookup k = l.lookup k
  | [], _, _, _ => rfl
  | (j, c) :: L, l, k, h => by
    have hkj : k ≠ j := fun e => h (j, c) List.mem_cons_self e.symm
    have hb : (k == j) = false := by simp [hkj]
    simp only [List.cons_append, List.lookup, hb]
    exact lookup_append_of_not_mem_ex L l fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- **The far sides of the fresh crossings read the ports of `V` backwards, against their passages.** -/
theorem slUncupped_hVfar (F : SLUncupFacts Cat K ops scale r R d N) :
    (r.slVFar ops R d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) =
      (r.slV d).reverse.map fun x => (Cat.flatAddr R.program x.1, !x.2) := by
  have hlt : r.slTuIdx d < (r.sbRrTrees d).length := (List.getElem?_eq_some_iff.mp F.hidx).1
  have hkT : ((r.slTreeRec ops R d).trees.flatMap RTree.keys).Nodup :=
    (slTreeRec_perm ops r R d treeAdd_keys F.hidx F.hdarts F.hE).nodup_iff.mpr F.hkeys
  set n := r.slNV₀ d with hn
  -- the passages of the fresh crossings
  have hsd : ∀ j, j < n → Record.sideDual (r.slUncupped ops scale R d N) (r.slBoxKf ops R d j) 1 =
      !Record.sideDual (r.slTreeRec ops R d) (tItem (r.slTu₀ d) j).key (tItem (r.slTu₀ d) j).sideCode := by
    intro j hj
    have hinv : (Record.crossingInvs (r.slUncupped ops scale R d N)).lookup (r.slBoxKf ops R d j) =
        some (freshInv (r.slTreeRec ops R d) (r.slTu₀ d) j) := by
      rw [slUncupped_eq_stage, boxStage_invs]
      rw [List.append_assoc, lookup_append_of_not_mem_ex]
      · refine lookup_append_of_mem_ex _ ?_ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        rw [List.map_map]
        refine List.Nodup.map (fun a b hab => ?_) List.nodup_range
        simp [slBoxKf] at hab; omega
      · intro x hx hxk
        rw [flatMap_crossingsKI_T] at hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        have hkn : (c.1, c.2.1) ∈ ((r.slTreeRec ops R d).boxBase (r.slVT d)).flatMap RTree.crossingsKN := by
          rw [flatMap_crossingsKN_T]
          refine List.mem_map.mpr ⟨c, ?_, rfl⟩
          obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
          exact List.mem_flatMap.mpr ⟨t, List.mem_append_left _ ht, hct⟩
        have h1 := slBase_cross_lt ops r R d hkn
        have h2 := slFreshKey_ge ops r R d j
        simp only at hxk h1
        omega
    unfold Record.sideDual
    rw [hinv]
    rfl
  have hV : r.slV d = (List.range n).map fun j => (r.slV d).getD j (0, false) := by
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
    simp [List.getElem?_eq_getElem h1]
  rw [hV, slVFar_eq]
  unfold slFK
  simp only [List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < n := List.mem_range.mp hj
  simp only [Function.comp_apply, Nat.zero_add, Record.itemPortIn, RItem.sideCode, farSide]
  rw [hsd j hj', slV_getD ops r R d hlt hkT hj']

end Facts

end Record

end SymPlGH.Paper.Section14Record
