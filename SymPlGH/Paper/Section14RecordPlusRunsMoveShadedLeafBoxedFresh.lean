module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroup
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalFirst
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLink

/-!
# The runs of the shaded doubled leaf: the fresh crossings of the record after the box (proof of Lemma 14.23)

The keys of the fresh crossings of the entries of `V` (`Record.slBoxPs`) are distinct (`Record.slBoxPs_keys_nodup`) and
lie above every key of the record before the box (`Record.slBoxPs_key_ge`): above the keys of the trees after the box
other than the fresh crossings (`Record.slBoxTrees₀_fresh`), and above the keys of the items that `W` and the box face
read after the box (`Record.slBox_zk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

theorem slBoxPs_keys_nodup : ((r.slBoxPs ops scale R d N).map Prod.fst).Nodup := by
  rw [slBoxPs_fst]
  exact List.Nodup.map (fun a b h => by simpa using h) List.nodup_range

theorem slBoxPs_key_ge {κ : ℕ} (h : κ ∈ (r.slBoxPs ops scale R d N).map Prod.fst) :
    (r.slPreBox ops R d).sbKeyBound ≤ κ := by
  rw [slBoxPs_fst] at h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
  unfold slFreshKey; omega

theorem slPreBox_key_lt {κ : ℕ} (h : κ ∈ (r.slPreBox ops R d).trees.flatMap RTree.keys) :
    κ < (r.slPreBox ops R d).sbKeyBound :=
  lt_foldr_max_succ _ κ (List.mem_append_left _ h)

theorem slPreBox_item_lt {it : RItem} (h : it ∈ (r.slPreBox ops R d).allItems) :
    it.key < (r.slPreBox ops R d).sbKeyBound :=
  lt_foldr_max_succ _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨it, h, rfl⟩))

/-- **A tree after the box other than the fresh crossings** is a tree before the box, or has no keys. -/
theorem slBoxTrees₀_sub {t : RTree} (ht : t ∈ (r.slBoxTrees₀ d).map Prod.snd ++
      (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)) :
    t ∈ (r.slPreBox ops R d).trees ∨ t = .equality .nil := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at ht
  show t ∈ (r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++ r.stretches.flatMap (fun s => s.2.map Prod.snd) ∨ _
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  rcases ht with ⟨v, hv, rfl⟩ | ⟨s, hs, g, hg, rfl⟩
  · unfold slBoxTrees₀ at hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact .inl (.inl ⟨v, .inl hv, rfl⟩)
      · exact .inr rfl
    · refine .inl (.inl ⟨v, .inr ?_, rfl⟩)
      rw [sbNewCross_eq]
      cases hs' : r.graph.slSide d
      · simp only [hs', Bool.false_eq_true, ↓reduceIte] at hv
        exact List.mem_append_right _ hv
      · simp only [hs', ↓reduceIte] at hv
        refine List.mem_append_left _ ?_
        unfold crossTreeOf
        cases hI : (r.sbParts d).sI.1 <;> simp only [hI] at hv ⊢ <;> exact hv
  · unfold slBoxStretches at hs
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
    refine .inl (.inr ⟨s₀, hs₀, g, ?_, rfl⟩)
    split at hg
    · exact (List.mem_filter.mp hg).1
    · exact hg

theorem slBoxRec_trees_mem {t : RTree} (ht : t ∈ (r.slBoxRec ops scale R d N).trees) :
    t ∈ (r.slBoxTrees₀ d).map Prod.snd ++ (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd) ∨
      t ∈ (r.slBoxPs ops scale R d N).map (fun x => RTree.crossing x.1 x.2 true (.equality .nil)) := by
  have e : (r.slBoxRec ops scale R d N).trees = (r.slBoxTrees₀ d).map Prod.snd ++
      ((r.slBoxPs ops scale R d N).map (fun x => RTree.crossing x.1 x.2 true (.equality .nil)) ++
        (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)) := by
    show ((r.slBoxTrees ops scale R d N).map Prod.snd ++ _) = _
    unfold slBoxTrees slBoxTrees₀
    simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]; rfl
  rw [e] at ht
  simp only [List.mem_append] at ht ⊢
  tauto

/-- **A crossing after the box** is a crossing before the box, or a fresh crossing. -/
theorem slBoxRec_cross {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems (r.slBoxRec ops scale R d N)) :
    (κ, p) ∈ Record.crossingItems (r.slPreBox ops R d) ∨ (κ, p) ∈ r.slBoxPs ops scale R d N := by
  unfold Record.crossingItems at h
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
  rcases slBoxRec_trees_mem ops scale r R d N ht with ht | ht
  · rcases slBoxTrees₀_sub ops r R d ht with ht | rfl
    · exact .inl (List.mem_flatMap.mpr ⟨t, ht, hx⟩)
    · simp [RTree.crossingsKN, RForest.crossingsKN] at hx
  · obtain ⟨x, hx', rfl⟩ := List.mem_map.mp ht
    simp only [RTree.crossingsKN, RForest.crossingsKN, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact .inr hx'

/-- **A readout leaf after the box** is a readout leaf before the box. -/
theorem slBoxRec_readB {κ p d' : ℕ} (h : (κ, p, d') ∈ Record.readoutItems (r.slBoxRec ops scale R d N)) :
    (κ, p, d') ∈ Record.readoutItems (r.slPreBox ops R d) := by
  unfold Record.readoutItems at h
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
  rcases slBoxRec_trees_mem ops scale r R d N ht with ht | ht
  · rcases slBoxTrees₀_sub ops r R d ht with ht | rfl
    · exact List.mem_flatMap.mpr ⟨t, ht, hx⟩
    · simp [RTree.readoutsKND, RForest.readoutsKND] at hx
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
    simp [RTree.readoutsKND, RForest.readoutsKND] at hx

/-- **The crossings after the box have one node for each key, no key of a readout leaf, and nodes on the program**,
when the crossings before the box do. -/
theorem slBoxRec_crossFacts
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (r.slPreBox ops R d) →
      (κ, p') ∈ Record.crossingItems (r.slPreBox ops R d) → p = p')
    (hcrl : ∀ κ p, (κ, p) ∈ Record.crossingItems (r.slPreBox ops R d) → p < R.program.length)
    (hdisj : ∀ κ p p' d', (κ, p) ∈ Record.crossingItems (r.slPreBox ops R d) →
      (κ, p', d') ∈ Record.readoutItems (r.slPreBox ops R d) → False)
    (hNV : ∀ x ∈ r.slBoxPs ops scale R d N, x.2 < R.program.length) :
    (∀ κ p p', (κ, p) ∈ Record.crossingItems (r.slBoxRec ops scale R d N) →
      (κ, p') ∈ Record.crossingItems (r.slBoxRec ops scale R d N) → p = p') ∧
    (∀ κ p, (κ, p) ∈ Record.crossingItems (r.slBoxRec ops scale R d N) → p < R.program.length) ∧
    (∀ κ p p' d', (κ, p) ∈ Record.crossingItems (r.slBoxRec ops scale R d N) →
      (κ, p', d') ∈ Record.readoutItems (r.slBoxRec ops scale R d N) → False) := by
  have hcrS : ∀ κ p, (κ, p) ∈ Record.crossingItems (r.slPreBox ops R d) → κ < (r.slPreBox ops R d).sbKeyBound :=
    fun κ p h => by
      unfold Record.crossingItems at h
      obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h
      exact slPreBox_key_lt ops r R d (List.mem_flatMap.mpr ⟨t, ht, RTree.crossKey_mem t _ hx⟩)
  have hps : ∀ x ∈ r.slBoxPs ops scale R d N, (r.slPreBox ops R d).sbKeyBound ≤ x.1 := fun x hx =>
    slBoxPs_key_ge ops scale r R d N (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hpsu : ∀ κ p p', (κ, p) ∈ r.slBoxPs ops scale R d N → (κ, p') ∈ r.slBoxPs ops scale R d N → p = p' := by
    intro κ p p' h h'
    have hnd := slBoxPs_keys_nodup ops scale r R d N
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem h'
    have hij : i = j := by
      have e1 : ((r.slBoxPs ops scale R d N).map Prod.fst)[i]'(by simpa using hi) =
          ((r.slBoxPs ops scale R d N).map Prod.fst)[j]'(by simpa using hj) := by simp [hie, hje]
      exact (List.Nodup.getElem_inj_iff hnd).mp e1
    subst hij
    rw [hie] at hje; exact (Prod.mk.inj hje).2
  refine ⟨fun κ p p' h h' => ?_, fun κ p h => ?_, fun κ p p' d' h h' => ?_⟩
  · rcases slBoxRec_cross ops scale r R d N h with h | h <;>
      rcases slBoxRec_cross ops scale r R d N h' with h' | h'
    · exact hcu κ p p' h h'
    · have := hcrS κ p h; have := hps _ h'; simp at this; omega
    · have := hcrS κ p' h'; have := hps _ h; simp at this; omega
    · exact hpsu κ p p' h h'
  · rcases slBoxRec_cross ops scale r R d N h with h | h
    · exact hcrl κ p h
    · exact hNV _ h
  · have h'' := slBoxRec_readB ops scale r R d N h'
    rcases slBoxRec_cross ops scale r R d N h with h | h
    · exact hdisj κ p p' d' h h''
    · have h1 := hps _ h
      unfold Record.readoutItems at h''
      obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp h''
      have h2 := slPreBox_key_lt ops r R d (List.mem_flatMap.mpr ⟨t, ht, RTree.readKey_mem t _ hx⟩)
      simp at h1 h2; omega

/-- **The trees after the box other than the fresh crossings** have their keys below the fresh ones. -/
theorem slBoxTrees₀_fresh :
    ∀ κ ∈ (r.slBoxPs ops scale R d N).map Prod.fst, κ ∉ (((r.slBoxTrees₀ d).map Prod.snd ++
      (r.slBoxStretches d).flatMap (fun s => s.2.map Prod.snd)).flatMap RTree.keys) := by
  intro κ hκ hm
  have hge := slBoxPs_key_ge ops scale r R d N hκ
  have hlt : κ < (r.slPreBox ops R d).sbKeyBound := by
    apply slPreBox_key_lt
    simp only [List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_map] at hm
    show κ ∈ (((r.sbRrTrees d ++ r.sbNewCross d).map Prod.snd ++
      r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys)
    simp only [List.flatMap_append, List.mem_append, List.mem_flatMap, List.mem_map]
    rcases hm with ⟨t, ⟨v, hv, rfl⟩, hk⟩ | ⟨t, ⟨s, hs, ht⟩, hk⟩
    · unfold slBoxTrees₀ at hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · exact .inl ⟨v.2, ⟨v, .inl hv, rfl⟩, hk⟩
        · simp [RTree.keys, RForest.keys] at hk
      · refine .inl ⟨v.2, ⟨v, .inr ?_, rfl⟩, hk⟩
        rw [sbNewCross_eq]
        cases hs' : r.graph.slSide d
        · simp only [hs', Bool.false_eq_true, ↓reduceIte] at hv
          exact List.mem_append_right _ hv
        · simp only [hs', ↓reduceIte] at hv
          refine List.mem_append_left _ ?_
          unfold crossTreeOf
          cases hI : (r.sbParts d).sI.1 <;> simp only [hI] at hv ⊢ <;> exact hv
    · unfold slBoxStretches at hs
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      obtain ⟨g, hg, rfl⟩ := ht
      refine .inr ⟨g.2, ⟨s₀, hs₀, g, ?_, rfl⟩, hk⟩
      split at hg
      · exact (List.mem_filter.mp hg).1
      · exact hg
  omega

/-- **The items that `W` and the box face read after the box** have their keys below the fresh ones. -/
theorem slBox_zk (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) :
    ∀ x ∈ (r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d, x.key ∉ (r.slBoxPs ops scale R d N).map Prod.fst := by
  intro x hx hk
  have hge := slBoxPs_key_ge ops scale r R d N hk
  have hread : x ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD (Section14Record.faceOf r (r.graph.L d))
      ([], [], 0)) := by
    rw [slPreBox_reading_W ops r R d hW, slPreRead_blocks]
    simp only [List.mem_append] at hx ⊢
    unfold slBoxCr at hx
    unfold slBoxL slBoxX
    cases hs : r.graph.slSide d <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, List.map_append,
      List.mem_append] at hx ⊢ <;> tauto
  have hlt := slPreBox_item_lt ops r R d (mem_allItems_of_faceReading hread)
  omega

/-- The items that `W` and the box face read after the box, other than the fresh crossings, are items of the reading of
`W` before the box, each at most once. -/
theorem slBox_rest_subperm : ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d).Subperm (r.slPreRead d) := by
  classical
  rw [slPreRead_blocks, List.subperm_ext_iff]
  intro x _
  unfold slBoxCr slBoxL slBoxX
  cases r.graph.slSide d <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.count_append] <;> omega

theorem slFarIts_pairs (PS : List (ℕ × ℕ)) : (slFarIts PS).map RItem.vacPair = (PS.map Prod.fst).map (·, some true) := by
  simp [slFarIts, RItem.vacPair]

theorem slNearIts_pairs (PS : List (ℕ × ℕ)) :
    (slNearIts PS).map RItem.vacPair = (PS.map Prod.fst).map (·, some false) := by
  simp [slNearIts, RItem.vacPair]

/-- **The items that `W` and the box face read after the box have distinct keys and sides.** -/
theorem slBox_nd (hW : Section14Record.faceOf r (r.graph.L d) < r.faces.length)
    (hkeyed : ((r.slPreBox ops R d).allItems.map RItem.vacPair).Nodup) :
    (((slFarIts (r.slBoxPs ops scale R d N) ++ (r.slBoxSg d ++ r.slBoxM d)) ++
      (r.slBoxCr d ++ (slNearIts (r.slBoxPs ops scale R d N)).reverse)).map RItem.vacPair).Nodup := by
  classical
  have hW' : Section14Record.faceOf r (r.graph.L d) < (r.slPreBox ops R d).faces.length := by
    rw [slPreBox_faces_length]; exact hW
  have hrd := faceReading_nodup_of_keyed hkeyed hW'
  rw [slPreBox_reading_W ops r R d hW] at hrd
  have hrest : (((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d).map RItem.vacPair).Nodup :=
    by
      obtain ⟨l, hp, hs⟩ := slBox_rest_subperm r d
      exact ((hp.map RItem.vacPair).nodup_iff).mp ((hs.map RItem.vacPair).nodup hrd)
  have hzk := slBox_zk ops scale r R d N hW
  have hps := slBoxPs_keys_nodup ops scale r R d N
  set PS := r.slBoxPs ops scale R d N
  have hperm : ((slFarIts PS ++ (r.slBoxSg d ++ r.slBoxM d)) ++ (r.slBoxCr d ++ (slNearIts PS).reverse)).Perm
      ((slFarIts PS ++ (slNearIts PS).reverse) ++ ((r.slBoxSg d ++ r.slBoxM d) ++ r.slBoxCr d)) := by
    rw [List.perm_iff_count]; intro a; simp only [List.count_append, List.append_assoc]; omega
  refine ((hperm.map RItem.vacPair).nodup_iff).mpr ?_
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨?_, hrest, ?_⟩
  · rw [List.map_append, List.map_reverse, slFarIts_pairs, slNearIts_pairs]
    refine List.nodup_append.mpr ⟨hps.map (fun a b h => by simpa using h),
      (List.nodup_reverse).mpr (hps.map (fun a b h => by simpa using h)), ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_reverse, List.mem_map] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, h⟩ := hy
    simp at h
  · intro x hx y hy hxy
    subst hxy
    rw [List.map_append, List.map_reverse, slFarIts_pairs, slNearIts_pairs] at hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_append, List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨κ, hκ, h⟩ | ⟨κ, hκ, h⟩ <;>
    · simp only [RItem.vacPair, Prod.mk.injEq] at h
      exact hzk it hit (h.1 ▸ List.mem_map.mpr hκ)

end Record

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

/-- **The record after the box has the program and the expressions of `R`**, so it is typed, covered and backward
when `R` is. -/
theorem slBoxRec_RFacts (hT : R.WellTyped K) (hcov : R.Covered Cat K) (hB : Backward R.program)
    (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program) :
    (r.slBoxRec ops scale R d N).WellTyped K ∧ (r.slBoxRec ops scale R d N).Covered Cat K ∧
      Backward (r.slBoxRec ops scale R d N).program ∧ Cat.WordsListed (r.slBoxRec ops scale R d N).program ∧
      Cat.OldWords (r.slBoxRec ops scale R d N).program :=
  ⟨hT, hcov, hB, hWL, hOW⟩

end Record

end SymPlGH.Paper.Section14Record
