module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreItems
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverFaces
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFold

/-!
# The faces away from the bigon before the normal forms are covered (proof of Lemma 14.23)

Before the normal forms of the shaded bigon, the faces other than the two across the bigon read their old items
re-rooted (`Record.sbRR`) (`Record.sbPreFaces`). The record with the program of the move (`Record.sbR`) and the
crossings, readout leaves and contour of the trees before the normal forms (`Record.sbW₀`) covers them
(`Record.sbW₀_cover`): the letter `k` of the side `c` of `κ` is read as the letter `k` of the re-rooted side
(`Record.sbRrSlot`), and an occurrence at an old side is an occurrence at the re-rooted side, the crossing flipped at
the keys of the paths being a crossing before the normal forms with the inverted passage.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The side of an item with the side code `c`. -/
def sbCodeSide (c : ℕ) : Option Bool := if c = 0 then some false else if c = 1 then some true else none

theorem sbCodeSide_sideCode (it : RItem) : sbCodeSide it.sideCode = it.side := by
  rcases it with ⟨κ, _ | _ | _, p⟩ <;> rfl

namespace Record

variable (r : Record) (d : ℕ)

/-- The re-rooting on the letters of the readings. -/
def sbRrSlot (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  ((r.sbRR d ⟨s.1, sbCodeSide s.2.1, 0⟩).key, (r.sbRR d ⟨s.1, sbCodeSide s.2.1, 0⟩).sideCode, s.2.2)

theorem sbRR_node (it : RItem) : (r.sbRR d it).node = it.node := by
  unfold sbRR RItem.reroot
  rcases it with ⟨κ, _ | _ | _, p⟩ <;> simp only <;> split_ifs <;> rfl

theorem sbRR_keySide (it : RItem) (n : ℕ) :
    (r.sbRR d it).key = (r.sbRR d ⟨it.key, it.side, n⟩).key ∧
      (r.sbRR d it).side = (r.sbRR d ⟨it.key, it.side, n⟩).side := by
  unfold sbRR RItem.reroot
  rcases it with ⟨κ, _ | _ | _, p⟩ <;> simp only <;> split_ifs <;> simp_all

theorem sbRrSlot_item (it : RItem) (k : ℕ) :
    r.sbRrSlot d (it.key, it.sideCode, k) = ((r.sbRR d it).key, (r.sbRR d it).sideCode, k) := by
  unfold sbRrSlot
  rw [sbCodeSide_sideCode]
  obtain ⟨e₁, e₂⟩ := r.sbRR_keySide d it 0
  simp only [RItem.sideCode, e₁, e₂]

/-- The two faces across the bigon. -/
def sbOtherIdx : List ℕ :=
  (List.range r.faces.length).filter fun i => decide (i ≠ r.sbI₁ d ∧ i ≠ r.sbI₂ d)

/-- **The faces away from the bigon before the normal forms**: their old items re-rooted. -/
def sbPreFaces : List (List ℕ × List (List RItem) × ℕ) :=
  (r.sbOtherIdx d).map fun i =>
    ((r.faces.getD i ([], [], 0)).1, (r.faces.getD i ([], [], 0)).2.1.map (List.map (r.sbRR d)),
      (r.faces.getD i ([], [], 0)).2.2)

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The record before the move with the program of the move. -/
def sbR : Record := { r with program := (r.sbF d ops).program }

/-- **The record before the normal forms**: the program of the move, the crossings, readout leaves and contour of
the trees before the normal forms, and the faces away from the bigon. -/
def sbW₀ : Record := (r.sbR d ops).withState (treesState (r.sbPreTrees d) (r.sbS₀ d)) (r.sbPreFaces d)

theorem sbPreFaces_length : (r.sbPreFaces d).length = (r.sbOtherIdx d).length := by simp [sbPreFaces]

theorem sbPreFaces_getD {j : ℕ} (hj : j < (r.sbOtherIdx d).length) :
    (r.sbPreFaces d).getD j ([], [], 0) =
      (((r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0))).1,
        (r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.1.map (List.map (r.sbRR d)),
        (r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.2) := by
  unfold sbPreFaces
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]

theorem sbOtherIdx_lt {j : ℕ} (hj : j < (r.sbOtherIdx d).length) : (r.sbOtherIdx d)[j] < r.faces.length := by
  have hm := List.getElem_mem hj
  generalize (r.sbOtherIdx d)[j] = i at hm ⊢
  unfold sbOtherIdx at hm
  exact List.mem_range.mp (List.mem_filter.mp hm).1

/-- **The readings of the faces before the normal forms are the old readings re-rooted.** -/
theorem sbW₀_slots {j : ℕ} (hj : j < (r.sbOtherIdx d).length) :
    Record.readingSlots Cat (r.sbW₀ d ops) j =
      (Record.readingSlots Cat (r.sbR d ops) ((r.sbOtherIdx d)[j])).map (r.sbRrSlot d) := by
  unfold Record.readingSlots Record.faceReading
  have hf : (r.sbW₀ d ops).faces = r.sbPreFaces d := rfl
  have hf' : (r.sbR d ops).faces = r.faces := rfl
  rw [hf, hf', r.sbPreFaces_getD d hj]
  simp only []
  have e : ((r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.1.map (List.map (r.sbRR d))).reverse.flatten =
      ((r.faces.getD ((r.sbOtherIdx d)[j]) ([], [], 0)).2.1.reverse.flatten).map (r.sbRR d) := by
    simp [List.map_flatten, List.map_reverse]
  rw [e, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun it _ => ?_
  have hI : Record.itemLen Cat (r.sbW₀ d ops) = Record.itemLen Cat (r.sbR d ops) := rfl
  rw [hI, r.sbRR_node d, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp, r.sbRrSlot_item d]

end Record

section Side

variable {r : Record} {d : ℕ} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- The keys of the two paths of the re-rooting. -/
abbrev sbPath (r : Record) (d : ℕ) : List ℕ := (r.sbParts d).vx.2 ++ (r.sbParts d).vy.2

theorem sbRrSlot_cross {κ c k : ℕ} (hb : ∀ x ∈ (r.sbParts d).vx.2, x < r.sbKeyBound) (hc : c < 2) :
    r.sbRrSlot d (κ, c, k) = (if κ ∈ sbPath r d then r.sbKeyBound + κ else κ,
      if κ ∈ sbPath r d then swapCode c else c, k) := by
  have hn : r.sbKeyBound + κ ∉ (r.sbParts d).vx.2 := fun hm => by have := hb _ hm; omega
  unfold Record.sbRrSlot Record.sbRR RItem.reroot
  interval_cases c <;>
  · by_cases h₁ : κ ∈ (r.sbParts d).vy.2 <;> by_cases h₂ : κ ∈ (r.sbParts d).vx.2 <;>
      simp [sbCodeSide, h₁, h₂, hn, RItem.sideCode, swapCode, nearSide, farSide, sbPath]

theorem sbRrSlot_read {κ k : ℕ} : r.sbRrSlot d (κ, 2, k) = (κ, 2, k) := by
  have e : sbCodeSide 2 = none := rfl
  unfold Record.sbRrSlot
  rw [e]
  unfold Record.sbRR RItem.reroot
  split_ifs <;> rfl

variable (hI : RunInv K r) (h : SBShape r d)
include hI h

omit h in
theorem sb_cross_keys_nodup :
    ((r.trees.flatMap RTree.crossT).map Prod.fst ++ (r.trees.flatMap RTree.readoutsKND).map Prod.fst).Nodup :=
  (keys_perm_flat r.trees).nodup_iff.mp hI.keysNodup

theorem sbPre_cross_keys_nodup :
    (((r.sbPreTrees d).flatMap RTree.crossT).map Prod.fst ++
      ((r.sbPreTrees d).flatMap RTree.readoutsKND).map Prod.fst).Nodup :=
  (keys_perm_flat _).nodup_iff.mp (Record.sbPre_keys h hI).1

/-- **An occurrence at an old side is an occurrence at the re-rooted side before the normal forms.** -/
theorem sbW₀_sideOcc {q κ c : ℕ} {sd : ℕ × Bool} (hs : Record.SideOcc Cat (r.sbR d ops) q κ c sd) :
    Record.SideOcc Cat (r.sbW₀ d ops) q (r.sbRrSlot d (κ, c, 0)).1 (r.sbRrSlot d (κ, c, 0)).2.1 sd := by
  have hnd := sb_cross_keys_nodup hI
  have hnd₀ := sbPre_cross_keys_nodup hI h
  have hcrR : ∀ x, x ∈ Record.crossingItems (r.sbR d ops) ↔ ∃ inv, (x.1, x.2, inv) ∈ r.trees.flatMap RTree.crossT := by
    intro x
    show x ∈ r.trees.flatMap RTree.crossingsKN ↔ _
    rw [← crossT_kn_flat]
    simp only [List.mem_map]
    exact ⟨fun ⟨c, hc, e⟩ => ⟨c.2.2, by rw [← e]; exact hc⟩, fun ⟨inv, hm⟩ => ⟨_, hm, rfl⟩⟩
  have hrdR : ∀ x, x ∈ Record.readoutItems (r.sbR d ops) ↔ x ∈ r.trees.flatMap RTree.readoutsKND := fun x => Iff.rfl
  have hcr₀ : ∀ x, x ∈ Record.crossingItems (r.sbW₀ d ops) ↔
      ∃ inv, (x.1, x.2, inv) ∈ (r.sbPreTrees d).flatMap RTree.crossT := by
    intro x
    unfold Record.sbW₀
    rw [Record.withState_cross]
    simp only [List.mem_map, treesState]
    exact ⟨fun ⟨c, hc, e⟩ => ⟨c.2.2, by rw [← e]; exact hc⟩, fun ⟨inv, hm⟩ => ⟨_, hm, rfl⟩⟩
  have hrd₀ : ∀ x, x ∈ Record.readoutItems (r.sbW₀ d ops) ↔ x ∈ (r.sbPreTrees d).flatMap RTree.readoutsKND := by
    intro x; unfold Record.sbW₀; rw [Record.withState_reads]; rfl
  have hinvR : Record.crossingInvs (r.sbR d ops) = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) :=
    (crossT_ki_flat r.trees).symm
  have hinv₀ : Record.crossingInvs (r.sbW₀ d ops) =
      ((r.sbPreTrees d).flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
    unfold Record.sbW₀; rw [Record.withState_invs]; rfl
  have hkeyR : ∀ x ∈ r.trees.flatMap RTree.crossT, x.1 < r.sbKeyBound := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    exact r.keys_lt_sbKeyBound t ht _ (RTree.crossT_keys t x hx)
  have hbx : ∀ x ∈ (r.sbParts d).vx.2, x < r.sbKeyBound := by
    intro x hx
    have hxX := sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX x hx
    have hmem : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2 ∈ r.trees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨_, List.getElem_mem h.ix_lt, rfl⟩
    exact r.keys_lt_sbKeyBound _ hmem x hxX
  have hexcl : ∀ (p p' dd : ℕ) (inv : Bool), (κ, p, inv) ∈ r.trees.flatMap RTree.crossT →
      (κ, p', dd) ∈ r.trees.flatMap RTree.readoutsKND → False := fun p p' dd inv h₁ h₂ =>
    List.disjoint_of_nodup_append hnd (List.mem_map_of_mem (f := Prod.fst) h₁)
      (List.mem_map_of_mem (f := Prod.fst) h₂)
  have hndR : (((r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2)).map Prod.fst).Nodup := by
    rw [List.map_map]; exact (List.nodup_append.mp hnd).1
  have hnd₀' : ((((r.sbPreTrees d).flatMap RTree.crossT).map fun c => (c.1, c.2.2)).map Prod.fst).Nodup := by
    rw [List.map_map]; exact (List.nodup_append.mp hnd₀).1
  obtain ⟨h1, p', h2, h3⟩ := hs
  rcases h1 with ⟨p₀, hp₀, hc⟩ | ⟨p₀, d₀, hp₀, hc⟩
  · obtain ⟨inv, hinv⟩ := (hcrR _).mp hp₀
    rw [sbRrSlot_cross hbx hc]
    have hmap : ∀ p i, (κ, p, i) ∈ r.trees.flatMap RTree.crossT →
        (κ, p, i).1 = κ ∧ ((if κ ∈ sbPath r d then r.sbKeyBound + κ else κ), p, if κ ∈ sbPath r d then !i else i) ∈
          (r.sbPreTrees d).flatMap RTree.crossT := by
      intro p i hm
      have := Record.sb_cross_pre h hI _ hm
      refine ⟨rfl, ?_⟩
      unfold crossFlip at this
      by_cases hS : κ ∈ sbPath r d
      · simp only [hS, ↓reduceIte] at this ⊢; exact this
      · simp only [hS, ↓reduceIte] at this ⊢; exact this
    have hmapC : ∀ p i, (κ, p, i) ∈ r.trees.flatMap RTree.crossT →
        ((if κ ∈ sbPath r d then r.sbKeyBound + κ else κ), p) ∈ Record.crossingItems (r.sbW₀ d ops) :=
      fun p i hm => (hcr₀ _).mpr ⟨_, (hmap p i hm).2⟩
    refine ⟨.inl ⟨p₀, hmapC p₀ inv hinv, ?_⟩, p', ?_, ?_⟩
    · split_ifs
      · exact swapCode_lt_two.mpr hc
      · exact hc
    · rcases h2 with hm | ⟨dd, hm⟩
      · obtain ⟨i, hi⟩ := (hcrR _).mp hm; exact .inl (hmapC p' i hi)
      · exact (hexcl p₀ p' dd inv hinv hm).elim
    · have hl₀ : (Record.crossingInvs (r.sbR d ops)).lookup κ = some inv := by
        rw [hinvR]; exact lookup_some_of hndR (List.mem_map.mpr ⟨_, hinv, rfl⟩)
      have hl₁ : (Record.crossingInvs (r.sbW₀ d ops)).lookup
          (if κ ∈ sbPath r d then r.sbKeyBound + κ else κ) = some (if κ ∈ sbPath r d then !inv else inv) := by
        rw [hinv₀]; exact lookup_some_of hnd₀' (List.mem_map.mpr ⟨_, (hmap p₀ inv hinv).2, rfl⟩)
      have hsd : Record.sideDual (r.sbW₀ d ops) (if κ ∈ sbPath r d then r.sbKeyBound + κ else κ)
          (if κ ∈ sbPath r d then swapCode c else c) = Record.sideDual (r.sbR d ops) κ c := by
        unfold Record.sideDual
        rw [hl₀, hl₁]
        by_cases hS : κ ∈ sbPath r d <;> interval_cases c <;> simp [hS, swapCode]
      rw [hsd]; exact h3
  · subst hc
    rw [sbRrSlot_read]
    refine ⟨.inr ⟨p₀, d₀, (hrd₀ _).mpr (Record.sb_reads_pre h _ hp₀), rfl⟩, p', ?_, ?_⟩
    · rcases h2 with hm | ⟨dd, hm⟩
      · obtain ⟨i, hi⟩ := (hcrR _).mp hm; exact (hexcl p' p₀ d₀ i hi hp₀).elim
      · exact .inr ⟨dd, (hrd₀ _).mpr (Record.sb_reads_pre h _ hm)⟩
    · have hsd : Record.sideDual (r.sbW₀ d ops) κ 2 = Record.sideDual (r.sbR d ops) κ 2 := by
        unfold Record.sideDual; split <;> split <;> simp_all
      rw [hsd]; exact h3

/-- **The faces away from the bigon before the normal forms are covered**, when the record before the move with the
program of the move is. -/
theorem sbW₀_cover (hc : FaceCover Cat K (r.sbR d ops)) :
    ∀ j < (r.sbW₀ d ops).faces.length, FaceCoverAt (Cat := Cat) (K := K) (r.sbW₀ d ops) j := by
  intro j hj
  have hj' : j < (r.sbOtherIdx d).length := by
    have : (r.sbW₀ d ops).faces = r.sbPreFaces d := rfl
    rw [this, Record.sbPreFaces_length] at hj; exact hj
  have hcont : Record.faceContent (r.sbW₀ d ops) j = Record.faceContent (r.sbR d ops) ((r.sbOtherIdx d)[j]) := by
    unfold Record.faceContent
    show ((r.sbPreFaces d).getD j ([], [], 0)).2.2 = _
    rw [Record.sbPreFaces_getD r d hj']; rfl
  have hp : (r.sbW₀ d ops).program = (r.sbR d ops).program := rfl
  have he : (r.sbW₀ d ops).exprs = (r.sbR d ops).exprs := rfl
  have eT : Record.nodeTagged Cat K (r.sbW₀ d ops) = Record.nodeTagged Cat K (r.sbR d ops) := by
    funext i; unfold Record.nodeTagged Record.exprLegs; rw [hp, he]
  have eL : (r.sbW₀ d ops).exprLegs K = (r.sbR d ops).exprLegs K := by
    funext i; unfold Record.exprLegs; rw [hp, he]
  refine faceCoverAt_ofFaceMap (r := r.sbR d ops) hp (r.sbRrSlot d) hj (Record.sbOtherIdx_lt r d hj')
    (Record.sbW₀_slots r d ops hj') (by rw [hcont, eT]) (by rw [hcont, eL]) ?_ hc
  intro q κ c sd hs _
  exact ⟨_, _, sd, sbW₀_sideOcc ops hI h hs, fun p _ => rfl⟩

end Side

end SymPlGH.Paper.Section14Record
