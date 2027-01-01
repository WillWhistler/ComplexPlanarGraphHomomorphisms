module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPostInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreMerged
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvKeyed

/-!
# The runs of the shaded doubled leaf: the items before the steps after the merge (Lemma 14.40)

Away from the final digon, an item before the steps (`Record.slS`: the items of the faces other than `W` and of the
new entries of the merged face), re-keyed, is an item of the tree of the hub before its normal form, or an item of a
tree that the move keeps, left alone by the re-keying (`Record.sl_S_cases`): the items of the tree of the leaf and of
the hanging trees of the leaf's side are read only in the removed entries of `R d` and `L d`. So the re-keyed items
before the steps have no key of the closed tree of the leaf, and their keys lie below the first fresh key of the
move (`Record.sl_S_keys`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **A key of a kept tree is no key of the two trees before their normal forms**, and lies below the key bound. -/
theorem sl_other_not_pre (hI : RunInv K r) (h : SLShape r d) {κ : ℕ}
    (ho : κ ∈ r.sbOtherVKeys d ∨ κ ∈ r.sbOtherSKeys d) :
    κ ∉ (r.slTx d).keys ∧ κ ∉ (r.slTy d).keys ∧ κ < r.sbKeyBound := by
  have c := sl_seg_count hI h κ
  have hpos : 0 < (r.sbOtherVKeys d).count κ + (r.sbOtherSKeys d).count κ := by
    rcases ho with ho | ho <;> (have := List.count_pos_iff.mpr ho; omega)
  have hlt : κ < r.sbKeyBound := sl_seg_lt hI h (by omega)
  refine ⟨fun hm => ?_, fun hm => ?_, hlt⟩
  · rcases sl_tx_keys_mem h hm with h' | h' | h' | h'
    · have := List.count_pos_iff.mpr h'; omega
    · omega
    · omega
    · have := List.count_pos_iff.mpr h'; omega
  · rcases sl_ty_keys_mem h hm with h' | h' | h' | h'
    · have := List.count_pos_iff.mpr h'; omega
    · omega
    · omega
    · have := List.count_pos_iff.mpr h'; omega

end Record

section Items

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **An item before the steps, re-keyed, is an item of the tree of the hub before its normal form, or an item of a
kept tree left alone by the re-keying**, away from the final digon. -/
theorem Record.sl_S_cases {r : Record} {d : ℕ} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) :
    ∀ it ∈ r.slS d, r.slRR d it ∈ (r.slHubPre d).ritems ∨
      (r.slRR d it = it ∧ (it.key ∈ r.sbOtherVKeys d ∨ it.key ∈ r.sbOtherSKeys d)) := by
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  have hcnt := sl_hub_counts hd hu ha
  obtain ⟨hRR, hF⟩ := sb_RR_of_denotes (K := K) hd
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hF d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hFS.RF]; exact ha.2.1
  set b := r.sbKeyBound
  set ih := if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy with hih
  set iu := if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix with hiu
  -- an item with a key of a kept tree is left alone
  have keep : ∀ {it : RItem}, (it.key ∈ r.sbOtherVKeys d ∨ it.key ∈ r.sbOtherSKeys d) → r.slRR d it = it := by
    intro it ho
    have c := Record.sl_seg_count hI hS it.key
    have hpos : 0 < (r.sbOtherVKeys d).count it.key + (r.sbOtherSKeys d).count it.key := by
      rcases ho with ho | ho <;> (have := List.count_pos_iff.mpr ho; omega)
    obtain ⟨-, nx', ny'⟩ := Record.sl_key_untouched hI hS (Record.sl_seg_lt hI hS (κ := it.key) (by omega))
      (fun hm => by have := List.count_pos_iff.mpr hm; omega) (fun hm => by have := List.count_pos_iff.mpr hm; omega)
      (fun hm => by have := List.count_pos_iff.mpr hm; omega) (fun hm => by have := List.count_pos_iff.mpr hm; omega)
    unfold Record.slRR; rw [RItem.reroot_eq_self _ ny', RItem.reroot_eq_self _ nx']
  -- the graft route
  have ghR : ∀ it ∈ (r.slGh d).ritems, r.slRR d it ∈ (r.slHubPre d).ritems := by
    intro it hit
    obtain ⟨hrr, hmem⟩ := Record.sl_gh_items hI hS hcnt hfin it hit
    rw [hrr]; exact hmem
  -- the exclusion of the removed entries
  have hLast : (r.slEn d).getLastD [] = r.slA d ++ r.slSegU d := by
    have hs := Record.sl_W_split hI hFS hRR hdc
    have e₁ : ∀ (a : List RItem) (m : List (List RItem)) (x y : List RItem),
        (a :: m ++ [x, y]).getLastD [] = y := by
      intro a m x y
      have : a :: m ++ [x, y] = (a :: m ++ [x]) ++ [y] := by simp
      rw [this, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
    rw [hs, e₁]
  intro it hit
  rcases Record.sl_S_src it hit with hold | hgh
  swap
  · exact Or.inl (ghR it hgh)
  obtain ⟨t, ht, hitt⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hold)
  have hkt := RTree.key_mem_keys_of_ritems t it hitt
  have c := Record.sl_seg_count hI hS it.key
  -- an item with a key that the graft of the hub does not hold
  have notGh : (it.key < b ∧ it.key ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∧
      it.key ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) ∨
      (it.key < b ∧ r.graph.slSide d = true ∧ it.key ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)) ∨
      (it.key < b ∧ r.graph.slSide d = false ∧ it.key ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) →
      ∀ g ∈ (r.slGh d).ritems, g.kside ≠ it.kside := by
    intro hn g hg e
    have hk : g.key = it.key := congrArg Prod.fst e
    rcases Record.sl_gh_keys (r := r) (d := d) g hg with h₁ | ⟨hs₁, h₁⟩ | ⟨hs₁, h₁⟩ <;> rw [hk] at h₁
    · rcases hn with ⟨h₂, -⟩ | ⟨h₂, -⟩ | ⟨h₂, -⟩ <;> omega
    · rcases hn with ⟨-, h₂, -⟩ | ⟨-, -, h₂⟩ | ⟨-, hs₂, -⟩
      · exact h₂ h₁
      · exact h₂ h₁
      · rw [hs₁] at hs₂; cases hs₂
    · rcases hn with ⟨-, -, h₂⟩ | ⟨-, hs₂, -⟩ | ⟨-, -, h₂⟩
      · exact h₂ h₁
      · rw [hs₁] at hs₂; cases hs₂
      · exact h₂ h₁
  rcases List.mem_append.mp ht with hv | hs
  · obtain ⟨v, hvV, rfl⟩ := List.mem_map.mp hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvV
    have hgk : r.vertexTrees.getD k (0, .equality .nil) = r.vertexTrees[k] := List.getD_eq_getElem _ _ hk
    by_cases hkh : k = ih
    · -- the old tree of the hub
      have hT : r.vertexTrees[k].2 = if r.graph.slSide d then r.sbX d else r.sbY d := by
        rw [← hgk, hkh, hih]; split <;> rfl
      rw [hT] at hitt
      exact Or.inl (Record.sl_hub_old_items hI hS hfin it hitt)
    by_cases hku : k = iu
    · -- the tree of the leaf: excluded
      exfalso
      have hleaf : r.vertexTrees[k] = r.vertexTrees.getD (r.vertexTrees.findIdx fun v =>
          decide (r.graph.SameCycle r.graph.L v.1 d)) (0, .equality .nil) := by
        rw [← hgk, hku, hiu]
        congr 1
        unfold Record.sbParts
        dsimp only
        unfold DartCode.sbE₂ DartCode.sbE₁ DartCode.slSide
        split <;> simp only [hFF]
      have hin := sl_leaf_items_entry hd hu hI ha hFS it (by rw [← hleaf]; exact hitt)
      rw [hLast] at hin
      have hkey : it.key ∈ (if r.graph.slSide d then r.sbY d else r.sbX d).keys := by
        have : r.vertexTrees[k].2 = if r.graph.slSide d then r.sbY d else r.sbX d := by
          rw [← hgk, hku, hiu]; split <;> rfl
        rw [← this]; exact hkt
      have hpos : 0 < (r.sbX d).keys.count it.key + (r.sbY d).keys.count it.key := by
        split at hkey <;> (have := List.count_pos_iff.mpr hkey; omega)
      have hlt0 : it.key < b ∧ it.key ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∧
          it.key ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
        refine ⟨Record.sl_seg_lt hI hS (by omega), fun hm => ?_, fun hm => ?_⟩
        · have := List.count_pos_iff.mpr hm; omega
        · have := List.count_pos_iff.mpr hm; omega
      have hin' : it ∈ r.slBs d ++ r.slA d ++ r.slSegU d := by
        rcases List.mem_append.mp hin with h₁ | h₁
        · exact List.mem_append_left _ (List.mem_append_right _ h₁)
        · exact List.mem_append_right _ h₁
      exact Record.sl_S_excl hI hFS hRR hdc hit hin' (notGh (Or.inl hlt0))
    · -- another vertex tree
      have ho : it.key ∈ r.sbOtherVKeys d := by
        refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD k (0, .equality .nil), List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩
        · have hx₁ : k ≠ (r.sbParts d).ix := fun e' => by
            rw [hih, hiu] at *; split at hkh <;> split at hku <;> simp_all
          have hy₁ : k ≠ (r.sbParts d).iy := fun e' => by
            rw [hih, hiu] at *; split at hkh <;> split at hku <;> simp_all
          simp [hk, hx₁, hy₁]
        · rw [hgk]; exact hkt
      exact Or.inr ⟨keep (Or.inl ho), Or.inl ho⟩
  · obtain ⟨s₀, hsS, hts⟩ := List.mem_flatMap.mp hs
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hts
    by_cases hks : ubKeep r.graph d s₀.1 = true
    · have ho : it.key ∈ r.sbOtherSKeys d :=
        List.mem_flatMap.mpr ⟨s₀, List.mem_filter.mpr ⟨hsS, hks⟩, List.mem_flatMap.mpr ⟨f, hf, hkt⟩⟩
      exact Or.inr ⟨keep (Or.inr ho), Or.inr ho⟩
    · have hfJI : f ∈ (r.sbParts d).J ++ (r.sbParts d).I := hS.removed.subset
        (List.mem_flatMap.mpr ⟨s₀, List.mem_filter.mpr ⟨hsS, by simpa using hks⟩, hf⟩)
      have hin := Record.sl_JI_items (r := r) (d := d) hRL hFF f hfJI it hitt
      have hfk : it.key ∈ (if f.1 then rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) else
          leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)) := by
        split
        · rename_i h1
          exact List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hfJI, by simp [h1]⟩, hkt⟩
        · rename_i h1
          exact List.mem_flatMap.mpr ⟨f, List.mem_filter.mpr ⟨hfJI, by simp [h1]⟩, hkt⟩
      cases hside : r.graph.slSide d <;> cases hf1 : f.1
      · -- the hub is `y`, the tree of the left side goes with the leaf: excluded
        exfalso
        rw [hf1] at hfk
        simp only [Bool.false_eq_true, ↓reduceIte] at hfk
        have := List.count_pos_iff.mpr hfk
        refine Record.sl_S_excl hI hFS hRR hdc hit (List.mem_append_left _ hin) (notGh ?_)
        refine Or.inr (Or.inr ⟨Record.sl_seg_lt hI hS (by omega), hside, fun hm => ?_⟩)
        have := List.count_pos_iff.mpr hm; omega
      · -- the hub is `y`, the tree of the right side goes into its graft
        have hm : it ∈ (r.slGh d).ritems := by
          unfold Record.slGh; rw [hside]
          exact ygR_ritems_right _ _ _ f hfJI hf1 it hitt
        exact Or.inl (ghR it hm)
      · -- the hub is `x`, the tree of the left side goes into its graft
        have hm : it ∈ (r.slGh d).ritems := by
          unfold Record.slGh; rw [hside]
          exact xgR_ritems_left _ _ _ f hfJI hf1 it hitt
        exact Or.inl (ghR it hm)
      · -- the hub is `x`, the tree of the right side goes with the leaf: excluded
        exfalso
        rw [hf1] at hfk
        simp only [↓reduceIte] at hfk
        have := List.count_pos_iff.mpr hfk
        refine Record.sl_S_excl hI hFS hRR hdc hit (List.mem_append_left _ hin) (notGh ?_)
        refine Or.inr (Or.inl ⟨Record.sl_seg_lt hI hS (by omega), hside, fun hm => ?_⟩)
        have := List.count_pos_iff.mpr hm; omega

/-- **The re-keyed items before the steps have no key of the closed tree of the leaf, and keys below the first fresh
key of the move**, away from the final digon. -/
theorem Record.sl_S_keys {r : Record} {d : ℕ} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false) :
    ∀ it ∈ r.slS d, (r.slRR d it).key ∉ (r.slTu₀ d).keys ∧ (r.slRR d it).key < (r.sbS₀ d).2 := by
  have hS := slShape_of_denotes hd hu hI ha
  have hcnt := sl_hub_counts hd hu ha
  have hlt := (Record.slPre_keys hI hS hcnt).2
  intro it hit
  rcases Record.sl_S_cases hd hu hI ha hfin it hit with hA | ⟨hrr, ho⟩
  · have hk := RTree.key_mem_keys_of_ritems _ _ hA
    cases hs : r.graph.slSide d
    · have hh : r.slHubPre d = r.slTy d := by unfold Record.slHubPre; rw [hs]; rfl
      rw [hh] at hk
      rw [Record.slTu₀_side_false r d hs]
      exact ⟨fun hm => Record.sl_XY_disj hI hS hm hk,
        hlt _ (List.mem_flatMap.mpr ⟨_, Record.slTy_mem_pre hS, hk⟩)⟩
    · have hh : r.slHubPre d = r.slTx d := by unfold Record.slHubPre; rw [hs]; rfl
      rw [hh] at hk
      rw [Record.slTu₀_side_true r d hs]
      exact ⟨fun hm => Record.sl_XY_disj hI hS hk hm,
        hlt _ (List.mem_flatMap.mpr ⟨_, Record.slTx_mem_pre hS, hk⟩)⟩
  · rw [hrr]
    obtain ⟨nx, ny, hb⟩ := Record.sl_other_not_pre hI hS ho
    refine ⟨fun hm => ?_, ?_⟩
    · cases hs : r.graph.slSide d
      · rw [Record.slTu₀_side_false r d hs] at hm; exact nx hm
      · rw [Record.slTu₀_side_true r d hs] at hm; exact ny hm
    · show it.key < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length
      omega

end Items

end SymPlGH.Paper.Section14Record
