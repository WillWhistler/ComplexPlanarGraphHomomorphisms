module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvDarts

/-!
# The unshaded bigon on records: the entries after the visit (Theorem 14.10, `The diagram`)

The entry of a dart `w` of a face after the visit (`WBVisitKeys.entry`) holds, up to order, the items it kept
(`WBVisitKeys.keptItems`: the stretch items of its edge and its sector items other than the sides of `κQ`, a sublist
of the old entry) and the new items (`WBVisitKeys.newItems`: the two sides of the crossings at the roots of the
hanging trees on its edge when the edge lies on `F₁`, and the entering and leaving sides of the visits of the corners
around its sector). So the items of all readings after the visit are, up to order, a sublist of the old items and the
new items of all darts (`visitRecord_allItems_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

attribute [local instance] Classical.propDecidable

theorem sublist_flatMap_of_mem {α β : Type} {f g : α → List β} :
    ∀ l : List α, (∀ x ∈ l, (f x).Sublist (g x)) → (l.flatMap f).Sublist (l.flatMap g)
  | [], _ => List.Sublist.refl _
  | x :: l, h => by
    simp only [List.flatMap_cons]
    exact (h x List.mem_cons_self).append (sublist_flatMap_of_mem l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem mem_zip_zip {α β γ : Type} : ∀ {l : List α} {m : List β} {n : List γ} {x : α} {y : β} {z : γ},
    ((x, y), z) ∈ (l.zip m).zip n → (x, z) ∈ l.zip n ∧ (y, z) ∈ m.zip n
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h
  | a :: l, b :: m, c :: n, x, y, z, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h ⊢
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · exact ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨h₁, h₂⟩ := mem_zip_zip h
      exact ⟨Or.inr h₁, Or.inr h₂⟩

theorem map_zip_zip_fst {α β γ : Type} : ∀ (l : List α) (m : List β) (n : List γ), l.length = m.length →
    l.length = n.length → ((l.zip m).zip n).map (fun a => a.1.1) = l
  | [], [], [], _, _ => rfl
  | a :: l, b :: m, c :: n, h₁, h₂ => by
    simp only [List.zip_cons_cons, List.map_cons]
    rw [map_zip_zip_fst l m n (by simpa using h₁) (by simpa using h₂)]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem map_zip_zip_snd {α β γ : Type} : ∀ (l : List α) (m : List β) (n : List γ), l.length = m.length →
    l.length = n.length → ((l.zip m).zip n).map (fun a => a.1.2) = m
  | [], [], [], _, _ => rfl
  | a :: l, b :: m, c :: n, h₁, h₂ => by
    simp only [List.zip_cons_cons, List.map_cons]
    rw [map_zip_zip_snd l m n (by simpa using h₁) (by simpa using h₂)]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

theorem map_zip_zip_thd {α β γ : Type} : ∀ (l : List α) (m : List β) (n : List γ), l.length = m.length →
    l.length = n.length → ((l.zip m).zip n).map (fun a => a.2) = n
  | [], [], [], _, _ => rfl
  | a :: l, b :: m, c :: n, h₁, h₂ => by
    simp only [List.zip_cons_cons, List.map_cons]
    rw [map_zip_zip_thd l m n (by simpa using h₁) (by simpa using h₂)]
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, h => by simp at h

/-- The stretch items of hanging trees with a crossing put at each root. -/
theorem ritems_mapIdx_crossing (P : ℕ) : ∀ (l : List (Bool × RTree)) (k : ℕ → ℕ),
    ((l.mapIdx fun j t => (⟨k j, some false, P⟩ : RItem) :: (t.2.ritems ++ [⟨k j, some true, P⟩])).flatten).Perm
      (l.flatMap (fun t => t.2.ritems) ++
        (List.range l.length).flatMap fun j => [(⟨k j, some false, P⟩ : RItem), ⟨k j, some true, P⟩])
  | [], _ => by simp
  | t :: l, k => by
    have ih := ritems_mapIdx_crossing P l (fun j => k (j + 1))
    simp only [List.mapIdx_cons, List.flatten_cons, List.flatMap_cons, List.length_cons, List.range_succ_eq_map,
      List.flatMap_map]
    rw [List.perm_iff_count] at ih ⊢
    intro c
    have := ih c
    simp only [List.count_append, List.count_cons, List.count_nil, Nat.succ_eq_add_one] at *
    omega

namespace WBVisitKeys

variable (r : Record) (V : WBVisitKeys)

/-- **The two sides of the crossings at the roots of the hanging trees on the edge `e`**, when it lies on `F₁`. -/
def fringeSides (e : ℕ) : List RItem :=
  if e ∈ V.host r then
    (List.range (stretch r e).length).flatMap fun j => [⟨V.fringeKey r e j, some false, V.PQ⟩,
      ⟨V.fringeKey r e j, some true, V.PQ⟩]
  else []

/-- **The new items of the entry of the dart `w`** with the dart `w'` before it. -/
def newItems (w w' : ℕ) : List RItem :=
  V.fringeSides r (r.graph.R w) ++ V.sectorX r (r.graph.R w') ++ V.sectorY r (r.graph.R w')

/-- **The items that the entry of the dart `w` keeps**: the stretch items of its edge, and its sector items other
than the sides of `κQ`. -/
def keptItems (w : ℕ) (its : List RItem) : List RItem :=
  r.stretchItems (r.graph.R w) ++ (its.drop (r.stretchItems (r.graph.R w)).length).filter (fun it => it.key != V.kQ)

theorem stretchItemsAfter_perm (e : ℕ) : (V.stretchItemsAfter r e).Perm (r.stretchItems e ++ V.fringeSides r e) := by
  unfold stretchItemsAfter fringeSides
  split
  · exact ritems_mapIdx_crossing V.PQ (stretch r e) (V.fringeKey r e)
  · simp

theorem entry_perm (w w' : ℕ) (its : List RItem) :
    (V.entry r w w' its).Perm (V.keptItems r w its ++ V.newItems r w w') := by
  have h := V.stretchItemsAfter_perm r (r.graph.R w)
  unfold entry keptItems newItems
  rw [List.perm_iff_count] at h ⊢
  intro c
  have := h c
  simp only [List.count_append] at *
  omega

theorem keptItems_sublist {w : ℕ} {its : List RItem} (h : r.stretchItems (r.graph.R w) <+: its) :
    (V.keptItems r w its).Sublist its := by
  obtain ⟨t, rfl⟩ := h
  unfold keptItems
  rw [List.drop_left]
  exact (List.Sublist.refl _).append List.filter_sublist

/-- The darts, the darts before them and the entries of a face. -/
def faceTriples (f : List ℕ × List (List RItem) × ℕ) : List ((ℕ × ℕ) × List RItem) :=
  (f.1.zip (f.1.rotate (f.1.length - 1))).zip f.2.1

theorem faceAfter_entries (f : List ℕ × List (List RItem) × ℕ) :
    (V.faceAfter r f).2.1 = (faceTriples f).map fun a => V.entry r a.1.1 a.1.2 a.2 := rfl

/-- **The items of a face after the visit**: the kept items and the new items, up to order. -/
theorem faceAfter_items_perm (f : List ℕ × List (List RItem) × ℕ) :
    (V.faceAfter r f).2.1.flatten.Perm
      ((faceTriples f).flatMap (fun a => V.keptItems r a.1.1 a.2) ++
        (faceTriples f).flatMap (fun a => V.newItems r a.1.1 a.1.2)) := by
  rw [faceAfter_entries, List.flatten_eq_flatMap, List.flatMap_map]
  exact perm_flatMap_append _ _ _ _ fun a _ => V.entry_perm r a.1.1 a.1.2 a.2

/-- The items of the readings depend on the darts and readings only. -/
theorem allItems_eq_of_shape {s s' : Record} (h : s'.faces.map (fun f => (f.1, f.2.1)) = s.faces.map (fun f => (f.1, f.2.1))) :
    s'.allItems = s.allItems := by
  have e : ∀ t : Record, t.allItems = (t.faces.map fun f => (f.1, f.2.1)).flatMap fun p => p.2.flatten := by
    intro t; unfold Record.allItems; rw [List.flatMap_map]
  rw [e s', e s, h]

/-- The kept items of all faces. -/
def allKept : List RItem := r.faces.flatMap fun f => (faceTriples f).flatMap fun a => V.keptItems r a.1.1 a.2

/-- The new items of all faces. -/
def allNew : List RItem := r.faces.flatMap fun f => (faceTriples f).flatMap fun a => V.newItems r a.1.1 a.1.2

/-- **The items of the readings after the visit**: the kept items and the new items, up to order. -/
theorem visitBase_allItems_perm : (V.visitBase r).allItems.Perm (V.allKept r ++ V.allNew r) := by
  unfold Record.allItems allKept allNew
  simp only [visitBase_faces, List.flatMap_map]
  exact perm_flatMap_append _ _ _ _ fun f _ => V.faceAfter_items_perm r f

theorem visitRecord_allItems {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop}
    {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen) :
    (V.visitRecord r ops).allItems = (V.visitBase r).allItems :=
  allItems_eq_of_shape (V.shapeKept_visitRecord r ops).shape

/-- **The kept items are a sublist of the old items**, when every entry starts with its stretch items. -/
theorem allKept_sublist (hE : r.EntriesStart) (hlen : ∀ f ∈ r.faces, f.2.1.length = f.1.length) :
    (V.allKept r).Sublist r.allItems := by
  unfold allKept Record.allItems
  refine sublist_flatMap_of_mem _ fun f hf => ?_
  have hl : f.1.length = (f.1.rotate (f.1.length - 1)).length := by simp
  have e : f.2.1.flatten = (faceTriples f).flatMap fun a => a.2 := by
    rw [← List.flatMap_id', show (fun x : List RItem => x) = id from rfl]
    unfold faceTriples
    conv_lhs => rw [← map_zip_zip_thd f.1 (f.1.rotate (f.1.length - 1)) f.2.1 hl (hlen f hf).symm]
    rw [List.flatMap_map]
    rfl
  rw [e]
  refine sublist_flatMap_of_mem _ fun a ha => V.keptItems_sublist r ?_
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨w, w'⟩ := a₁
  exact hE f hf (w, a₂) (mem_zip_zip ha).1

end WBVisitKeys

end SymPlGH.Paper.Section14Record
