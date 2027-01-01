module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvEntries

/-!
# The unshaded bigon on records: the new items of the readings (Theorem 14.10, `The diagram`)

The new items of all darts (`WBVisitKeys.allNew`) are the sides of the crossings at the roots of the hanging trees on
the edges of `F₁`, each edge read once from the face across it, and the entering and leaving sides of the visited
corners, each read once at the sector of the corner. Their keys and sides are distinct (`allNew_ks_nodup`), their keys
lie at or above `b`, and each is a side of a crossing of the trees after the visit (`allNew_mem_ritems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

attribute [local instance] Classical.propDecidable

theorem nodup_flatMap_of' {α β : Type} {l : List α} {f : α → List β} (hl : ∀ x ∈ l, (f x).Nodup)
    (hd : List.Pairwise (fun x y => ∀ a ∈ f x, ∀ b ∈ f y, a ≠ b) l) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hl x List.mem_cons_self, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (List.pairwise_cons.mp hd).2,
      fun a ha b hb => ?_⟩
    obtain ⟨y, hy, hb⟩ := List.mem_flatMap.mp hb
    exact (List.pairwise_cons.mp hd).1 y hy a ha b hb

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- The darts of all faces. -/
def allDarts : List ℕ := r.faces.flatMap Prod.fst

/-- The darts before the darts of all faces. -/
def allPrev : List ℕ := r.faces.flatMap fun f => f.1.rotate (f.1.length - 1)

theorem allPrev_perm : (allPrev r).Perm (allDarts r) := by
  unfold allPrev allDarts
  induction r.faces with
  | nil => exact List.Perm.refl _
  | cons f l ih =>
    simp only [List.flatMap_cons]
    exact (List.rotate_perm _ _).append ih

/-- **The new items of all darts, in three parts**: the fringe sides along the darts, the entering and the leaving
sides along the darts before them. -/
theorem allNew_perm (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length) : (V.allNew r).Perm
    ((allDarts r).flatMap (fun w => V.fringeSides r (r.graph.R w)) ++
      (allPrev r).flatMap (fun u => V.sectorX r (r.graph.R u)) ++
        (allPrev r).flatMap (fun u => V.sectorY r (r.graph.R u))) := by
  unfold allNew allDarts allPrev
  have per : ∀ f ∈ r.faces, ((faceTriples f).flatMap fun a => V.newItems r a.1.1 a.1.2).Perm
      (f.1.flatMap (fun w => V.fringeSides r (r.graph.R w)) ++
        (f.1.rotate (f.1.length - 1)).flatMap (fun u => V.sectorX r (r.graph.R u)) ++
          (f.1.rotate (f.1.length - 1)).flatMap (fun u => V.sectorY r (r.graph.R u))) := by
    intro f hf
    have hl : f.1.length = (f.1.rotate (f.1.length - 1)).length := by simp
    have e₁ : f.1.flatMap (fun w => V.fringeSides r (r.graph.R w)) =
        (faceTriples f).flatMap fun a => V.fringeSides r (r.graph.R a.1.1) := by
      conv_lhs => rw [← map_zip_zip_fst f.1 (f.1.rotate (f.1.length - 1)) f.2.1 hl (hlen f hf).symm]
      rw [List.flatMap_map]; rfl
    have e₂ : ∀ g : ℕ → List RItem, (f.1.rotate (f.1.length - 1)).flatMap g =
        (faceTriples f).flatMap fun a => g a.1.2 := by
      intro g
      conv_lhs => rw [← map_zip_zip_snd f.1 (f.1.rotate (f.1.length - 1)) f.2.1 hl (hlen f hf).symm]
      rw [List.flatMap_map]; rfl
    rw [e₁, e₂, e₂]
    unfold newItems
    rw [List.perm_iff_count]
    intro c
    simp only [List.count_flatMap, List.count_append, Function.comp_def]
    rw [sum_map_add', sum_map_add']
  have := perm_flatMap_append _ _ _ r.faces per
  refine this.trans ?_
  rw [List.flatMap_assoc, List.flatMap_assoc, List.flatMap_assoc, List.perm_iff_count]
  intro c
  simp only [List.count_append, List.count_flatMap, Function.comp_def]
  have := sum_map_add' (fun x : List ℕ × List (List RItem) × ℕ =>
      (x.1.map fun x => List.count c (V.fringeSides r (r.graph.R x))).sum)
    (fun x => ((x.1.rotate (x.1.length - 1)).map fun x => List.count c (V.sectorX r (r.graph.R x))).sum) r.faces
  omega

/-! ## The items of each part -/

theorem mem_fringeSides {e : ℕ} {it : RItem} (h : it ∈ V.fringeSides r e) :
    e ∈ V.host r ∧ ∃ j < (stretch r e).length, it.key = V.fringeKey r e j ∧ it.node = V.PQ := by
  unfold fringeSides at h
  split at h
  · next he =>
    obtain ⟨j, hj, hit⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hit
    refine ⟨he, j, List.mem_range.mp hj, ?_⟩
    rcases hit with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · simp at h

theorem fringeSides_ks_nodup {e : ℕ} (he : e < r.graph.count) : ((V.fringeSides r e).map RItem.ks).Nodup := by
  unfold fringeSides
  split
  · rw [List.map_flatMap]
    refine nodup_flatMap_of' (fun j _ => ?_) ?_
    · simp [RItem.ks]
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro j j' _ _ hne a ha b hb hab
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false, RItem.ks] at ha hb
      have hk : V.fringeKey r e j = V.fringeKey r e j' := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      exact hne (V.fringeKey_inj r he he hk).2
  · simp

theorem mem_sectorX {u : ℕ} {it : RItem} (h : it ∈ V.sectorX r u) :
    V.visited r (r.graph.L u) = true ∧ it = V.enterItem r (r.graph.L u) := by
  unfold sectorX at h
  split at h
  · next hv => exact ⟨hv, List.mem_singleton.mp h⟩
  · simp at h

theorem mem_sectorY {u : ℕ} {it : RItem} (h : it ∈ V.sectorY r u) :
    V.visited r (r.graph.Linv u) = true ∧ it = V.leaveItem r (r.graph.Linv u) := by
  unfold sectorY at h
  split at h
  · next hv => exact ⟨hv, List.mem_singleton.mp h⟩
  · simp at h

theorem sectorX_length_le (u : ℕ) : (V.sectorX r u).length ≤ 1 := by
  unfold sectorX; split <;> simp

theorem sectorY_length_le (u : ℕ) : (V.sectorY r u).length ≤ 1 := by
  unfold sectorY; split <;> simp

/-! ## Distinct keys and sides -/

variable {r V}

theorem nodup_flatMap_inj {α : Type} {l : List α} {f : α → List (ℕ × Option Bool)} (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup) (hd : ∀ x ∈ l, ∀ y ∈ l, ∀ a ∈ f x, a ∈ f y → x = y) : (l.flatMap f).Nodup := by
  refine nodup_flatMap_of' hf ?_
  refine List.Pairwise.imp_of_mem ?_ hl
  intro x y hx hy hne a ha b hb hab
  subst hab
  exact hne (hd x hx y hy a ha hb)

/-- **The new items of all darts have distinct keys and sides.** -/
theorem allNew_ks_nodup (hs : VisitSpot r V)
    (hfn : (r.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r.faces, ∀ i ∈ f.1, i < r.graph.count) ∧
      ∀ f ∈ r.faces, f.2.1.length = f.1.length) : ((V.allNew r).map RItem.ks).Nodup := by
  have hlt : ∀ w ∈ allDarts r, w < r.graph.count := by
    intro w hw
    obtain ⟨f, hf, hw⟩ := List.mem_flatMap.mp hw
    exact hfn.2.1 f hf w hw
  have hD : (allDarts r).Nodup := hfn.1
  have hD' : (allPrev r).Nodup := (allPrev_perm r).nodup_iff.mpr hD
  have hlt' : ∀ u ∈ allPrev r, u < r.graph.count := fun u hu => hlt u ((allPrev_perm r).subset hu)
  have hc := hs.code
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

end WBVisitKeys

end SymPlGH.Paper.Section14Record
