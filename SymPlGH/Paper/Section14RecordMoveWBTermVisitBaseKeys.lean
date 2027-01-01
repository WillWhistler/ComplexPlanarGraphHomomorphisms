module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvKeyed

/-!
# The unshaded bigon on records: distinct keys after the visit from the dart code (Theorem 14.10, `The diagram`)

The new items of all darts have distinct keys and sides when the dart code is read from a map
(`WBVisitKeys.allNew_ks_nodup_of_code`), and so do all items of the record after the visit when the base lies above
every key (`WBVisitKeys.visitBase_ks_nodup_of_code`).
-/

@[expose] public section

-- cleanup: merge with `allNew_ks_nodup` and the first conjunct of `visitBase_itemsKeyed`, which take `VisitSpot`.

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

attribute [local instance] Classical.propDecidable

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

/-- **The new items of all darts have distinct keys and sides.** -/
theorem allNew_ks_nodup_of_code (hc : r.graph.FromMap)
    (hfn : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
      ∀ f ∈ r.faces, f.2.1.length = f.1.length) : ((V.allNew r).map RItem.ks).Nodup := by
  have hlt : ∀ w ∈ allDarts r, w < r.graph.count := by
    intro w hw
    obtain ⟨f, hf, hw⟩ := List.mem_flatMap.mp hw
    exact hfn.2.1 f hf w hw
  have hD : (allDarts r).Nodup := hfn.1
  have hD' : (allPrev r).Nodup := (allPrev_perm r).nodup_iff.mpr hD
  have hlt' : ∀ u ∈ allPrev r, u < r.graph.count := fun u hu => hlt u ((allPrev_perm r).subset hu)
  have hR : ∀ w ∈ allDarts r, r.graph.R w < r.graph.count := fun w hw => hc.R_lt w (hlt w hw)
  refine ((V.allNew_perm r hfn.2.2).map RItem.ks).nodup_iff.mpr ?_
  simp only [List.map_append, List.map_flatMap]
  -- the three parts
  have hF : ((allDarts r).flatMap fun w => (V.fringeSides r (r.graph.R w)).map RItem.ks).Nodup := by
    refine nodup_flatMap_inj hD (fun w hw => V.fringeSides_ks_nodup r (hR w hw)) ?_
    intro w hw w' hw' a ha ha'
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    obtain ⟨it', hit', e⟩ := List.mem_map.mp ha'
    obtain ⟨-, j, -, hk, -⟩ := V.mem_fringeSides r hit
    obtain ⟨-, j', -, hk', -⟩ := V.mem_fringeSides r hit'
    have : it'.key = it.key := congrArg Prod.fst e
    rw [hk, hk'] at this
    have := (V.fringeKey_inj r (hR w' hw') (hR w hw) this).1
    exact (hc.R_inj (hlt w hw) (hlt w' hw') this.symm)
  have hX : ((allPrev r).flatMap fun u => (V.sectorX r (r.graph.R u)).map RItem.ks).Nodup := by
    refine nodup_flatMap_inj hD' (fun u _ => ?_) ?_
    · have := V.sectorX_length_le r (r.graph.R u)
      match h : V.sectorX r (r.graph.R u) with
      | [] => simp
      | [_] => simp
      | _ :: _ :: _ => rw [h] at this; simp at this
    · intro u hu u' hu' a ha ha'
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
      obtain ⟨it', hit', e⟩ := List.mem_map.mp ha'
      obtain ⟨-, rfl⟩ := V.mem_sectorX r hit
      obtain ⟨-, rfl⟩ := V.mem_sectorX r hit'
      have : V.b + r.graph.L (r.graph.R u') = V.b + r.graph.L (r.graph.R u) := congrArg Prod.fst e
      have hRu := hc.R_lt u (hlt' u hu)
      have hRu' := hc.R_lt u' (hlt' u' hu')
      exact hc.R_inj (hlt' u hu) (hlt' u' hu') (hc.L_inj _ hRu _ hRu' (by omega))
  have hY : ((allPrev r).flatMap fun u => (V.sectorY r (r.graph.R u)).map RItem.ks).Nodup := by
    refine nodup_flatMap_inj hD' (fun u _ => ?_) ?_
    · have := V.sectorY_length_le r (r.graph.R u)
      match h : V.sectorY r (r.graph.R u) with
      | [] => simp
      | [_] => simp
      | _ :: _ :: _ => rw [h] at this; simp at this
    · intro u hu u' hu' a ha ha'
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
      obtain ⟨it', hit', e⟩ := List.mem_map.mp ha'
      obtain ⟨-, rfl⟩ := V.mem_sectorY r hit
      obtain ⟨-, rfl⟩ := V.mem_sectorY r hit'
      have : V.b + r.graph.Linv (r.graph.R u') = V.b + r.graph.Linv (r.graph.R u) := congrArg Prod.fst e
      have hRu := hc.R_lt u (hlt' u hu)
      have hRu' := hc.R_lt u' (hlt' u' hu')
      exact hc.R_inj (hlt' u hu) (hlt' u' hu') (hc.Linv_inj hRu hRu' (by omega))
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hF, hX, ?_⟩, hY, ?_⟩
  · intro a ha b hb hab
    subst hab
    obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    obtain ⟨it', hit', e⟩ := List.mem_map.mp hb
    obtain ⟨-, j, -, hk, -⟩ := V.mem_fringeSides r hit
    obtain ⟨-, rfl⟩ := V.mem_sectorX r hit'
    have : V.cornerKey (r.graph.L (r.graph.R u)) = it.key := congrArg Prod.fst e
    rw [hk] at this
    exact absurd this (Nat.ne_of_lt (V.cornerKey_lt_fringeKey r (hc.L_lt _ (hc.R_lt u (hlt' u hu))) _ _))
  · intro a ha b hb hab
    subst hab
    obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨it', hit', e⟩ := List.mem_map.mp hb
    obtain ⟨hvis, rfl⟩ := V.mem_sectorY r hit'
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨w, hw, ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
      obtain ⟨-, j, -, hk, -⟩ := V.mem_fringeSides r hit
      have : V.cornerKey (r.graph.Linv (r.graph.R u)) = it.key := congrArg Prod.fst e
      rw [hk] at this
      exact absurd this (Nat.ne_of_lt (V.cornerKey_lt_fringeKey r (hc.Linv_lt_count (hc.R_lt u (hlt' u hu))) _ _))
    · obtain ⟨u', hu', ha⟩ := List.mem_flatMap.mp ha
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
      obtain ⟨-, rfl⟩ := V.mem_sectorX r hit
      simp only [enterItem, leaveItem, RItem.ks, cornerKey, Prod.mk.injEq, Option.some.injEq] at e
      obtain ⟨e₁, e₂⟩ := e
      have ex : r.graph.Linv (r.graph.R u) = r.graph.L (r.graph.R u') := by omega
      rw [ex] at e₂
      cases h : isRoot r (r.graph.L (r.graph.R u')) <;> simp [h] at e₂

/-- **All items of the record after the visit have distinct keys and sides**, when the dart code is read from a
map and the base lies above every key. -/
theorem visitBase_ks_nodup_of_code (hc : r.graph.FromMap) (hfresh : ∀ κ ∈ r.rtrees.flatMap RTree.keys, κ < V.b)
    (hfn : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
      ∀ f ∈ r.faces, f.2.1.length = f.1.length)
    (hE : r.EntriesStart) (hK : r.ItemsKeyed) : ((V.visitBase r).allItems.map RItem.ks).Nodup := by
  refine (((V.visitBase_allItems_perm r).map RItem.ks)).nodup_iff.mpr ?_
  rw [List.map_append, List.nodup_append]
  have hsub := (V.allKept_sublist r hE hfn.2.2).map RItem.ks
  refine ⟨hsub.nodup hK.1, allNew_ks_nodup_of_code hc hfn, fun a ha b hb hab => ?_⟩
  subst hab
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
  obtain ⟨it', hit', e⟩ := List.mem_map.mp hb
  have h₁ := hfresh _ (Record.key_mem_of_keyed hK ((V.allKept_sublist r hE hfn.2.2).subset hit))
  have h₂ := allNew_key_ge hfn.2.2 hit'
  have : it'.key = it.key := congrArg Prod.fst e
  omega

end WBVisitKeys

end SymPlGH.Paper.Section14Record
