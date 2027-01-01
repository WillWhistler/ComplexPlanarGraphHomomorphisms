module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvFits

/-!
# The sides of the crossing of the pass in the readings (proof of Theorem 14.10, `Clearing`, on records)

The items of the readings are keyed (`Record.ItemsKeyed`): no key and side occur twice. So the sides of the crossing
directly above the corner leaf of `k` occur only where `PassSpot` places them: the near side at the end of the entry
of `b`, the far side after the items of the stretch in the entry of `k`; every other entry reads no side of the
crossing of the pass (`passO_eq_of_ne`), and the entries of `b` and `k` change only there (`passO_b`, `passO_k`,
`passO_bk`). A new crossing has a fresh key, read nowhere (`passO_fresh`).

From this, the entries after the pass are the old entries changed in three places (`passE_eq_e₂`): the moved items
leave the start of the entry of `a` and the near side of the crossing of the pass ends the entry of `b`
(`Record.passE₁`), and the entry of `k` reads, after the items of its stretch, the moved items and the far side
(`Record.passE₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {letters : List ℕ} {r : Record} {k : ℕ}

/-- The key and side of an item. -/
def RItem.pair (it : RItem) : ℕ × Option Bool := (it.key, it.side)

/-- The darts of the faces with their faces. -/
def Record.passFaceDarts (r : Record) : List ((List ℕ × List (List RItem) × ℕ) × ℕ) :=
  r.faces.flatMap fun f => f.1.map fun i => (f, i)

theorem mem_faceDarts {f : List ℕ × List (List RItem) × ℕ} {i : ℕ} (hf : f ∈ r.faces) (hi : i ∈ f.1) :
    (f, i) ∈ r.passFaceDarts :=
  List.mem_flatMap.mpr ⟨f, hf, List.mem_map_of_mem hi⟩

theorem allItems_eq_faceDarts (hS : StageInv K letters r) :
    r.allItems = r.passFaceDarts.flatMap fun x => faceItems x.1 x.2 := by
  rw [Record.allItems, Record.passFaceDarts, List.flatMap_assoc]
  refine List.flatMap_congr fun f hf => ?_
  rw [List.flatMap_map, ← map_faceItems (hS.facesNodup.2.2 f hf) (face_nodup hS hf), List.flatMap_def]

/-- **Two items of the entries of distinct darts have distinct keys or sides.** -/
theorem pair_ne_of_dart_ne (hS : StageInv K letters r) {f g : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hg : g ∈ r.faces) {i j : ℕ} (hi : i ∈ f.1) (hj : j ∈ g.1) (hij : i ≠ j) {x y : RItem}
    (hx : x ∈ faceItems f i) (hy : y ∈ faceItems g j) : x.pair ≠ y.pair := by
  have hnd : (r.passFaceDarts.flatMap fun z => (faceItems z.1 z.2).map RItem.pair).Nodup := by
    have := hS.keyed.1
    rw [allItems_eq_faceDarts hS, List.map_flatMap] at this
    exact this
  rw [List.nodup_flatMap] at hnd
  haveI : Std.Symm fun (z w : (List ℕ × List (List RItem) × ℕ) × ℕ) =>
      List.Disjoint ((faceItems z.1 z.2).map RItem.pair) ((faceItems w.1 w.2).map RItem.pair) :=
    ⟨fun _ _ h => List.Disjoint.symm h⟩
  have hd := hnd.2.forall (mem_faceDarts hf hi) (mem_faceDarts hg hj) (by
    intro e; apply hij; exact congrArg Prod.snd e)
  intro e
  exact hd (List.mem_map_of_mem hx) (e ▸ List.mem_map_of_mem hy)

/-- The items of one entry have distinct keys or sides. -/
theorem entry_nodup (hS : StageInv K letters r) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ}
    (hi : i ∈ f.1) : ((faceItems f i).map RItem.pair).Nodup := by
  have hnd : (r.passFaceDarts.flatMap fun z => (faceItems z.1 z.2).map RItem.pair).Nodup := by
    have := hS.keyed.1
    rw [allItems_eq_faceDarts hS, List.map_flatMap] at this
    exact this
  rw [List.nodup_flatMap] at hnd
  exact hnd.1 _ (mem_faceDarts hf hi)

/-- **A list reading no side of the crossing `κ`.** -/
def KFree (κ : ℕ) (l : List RItem) : Prop := ∀ it ∈ l, ¬ (it.key = κ ∧ it.side.isSome = true)

theorem map_passRel_of_kfree {κ p' : ℕ} {l : List RItem} (h : KFree κ l) : l.map (passRel κ p') = l := by
  refine (List.map_congr_left (g := fun x => x) fun it hit => ?_).trans (List.map_id' _)
  unfold passRel
  rw [if_neg (h it hit)]

theorem kfree_append {κ : ℕ} {l₁ l₂ : List RItem} : KFree κ (l₁ ++ l₂) ↔ KFree κ l₁ ∧ KFree κ l₂ := by
  simp only [KFree, List.mem_append]
  exact ⟨fun h => ⟨fun it hi => h it (Or.inl hi), fun it hi => h it (Or.inr hi)⟩,
    fun h it hi => hi.elim (h.1 it) (h.2 it)⟩

/-! ## A new crossing -/

/-- **A new crossing is read nowhere.** -/
theorem passO_fresh (hS : StageInv K letters r) (hs : PassSpot r k) (hf : r.passFresh k = true)
    {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    KFree (r.passKey k) (faceItems f i) := by
  obtain ⟨-, -, -, -, -, -, -, hfr, -, hk'⟩ := passWs_facts hS hs
  rw [hfr] at hf
  have hnone := Option.isNone_iff_eq_none.mp hf
  rintro it hit ⟨hκ, -⟩
  have hlt : it.key < r.keyBound := lt_keyBound_of_mem r (by
    simp only [Record.usedKeys, List.mem_append, List.mem_map]
    refine Or.inr ⟨it, ?_, rfl⟩
    show it ∈ r.allItems
    rw [allItems_eq_faceDarts hS]
    exact List.mem_flatMap.mpr ⟨(f, i), mem_faceDarts hff hi, hit⟩)
  rw [hκ, hk' hnone] at hlt
  omega

/-! ## An old crossing -/

/-- The entry of a dart starts with the items of its stretch. -/
theorem take_stretch (hS : StageInv K letters r) {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces)
    (hk : k ∈ f.1) : (faceItems f k).take (r.passNR k) = r.stretchItems (r.graph.R k) := by
  obtain ⟨t, ht⟩ := stretch_prefix hS hff hk
  unfold Record.passNR
  rw [← ht]
  simp

section Old

variable (hS : StageInv K letters r) (hs : PassSpot r k) {κ p : ℕ} {inv : Bool}
  (hfd : r.passFound k = some (κ, p, inv))

/-- The old near side. -/
def oldNear (κ p : ℕ) : RItem := ⟨κ, some false, p⟩

/-- The old far side. -/
def oldFar (κ p : ℕ) : RItem := ⟨κ, some true, p⟩

include hS hs hfd in
/-- **Only the near side and the far side read the crossing of the pass**: in the entries of `b` and `k`. -/
theorem kside_cases {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) {it : RItem}
    (hit : it ∈ faceItems f i) (hk : it.key = κ) (hsome : it.side.isSome = true) :
    (i = r.passB k ∧ it.side = some false) ∨ (i = k ∧ it.side = some true) := by
  obtain ⟨fA, hfA, hbA, lA, hlA⟩ := hs.near κ p inv hfd
  obtain ⟨fC, hfC, hkC, lC, hlC⟩ := hs.far κ p inv hfd
  rcases hside : it.side with _ | s
  · rw [hside] at hsome; cases hsome
  · cases s
    · left
      refine ⟨?_, rfl⟩
      by_contra hne
      have hn : oldNear κ p ∈ faceItems fA (r.passB k) := by rw [hlA]; simp [oldNear]
      exact pair_ne_of_dart_ne hS hff hfA hi hbA hne hit hn (by simp [RItem.pair, oldNear, hk, hside])
    · right
      refine ⟨?_, rfl⟩
      by_contra hne
      have hn : oldFar κ p ∈ faceItems fC k := by
        apply List.mem_of_mem_drop (i := r.passNR k); rw [hlC]; simp [oldFar]
      exact pair_ne_of_dart_ne hS hff hfC hi hkC hne hit hn (by simp [RItem.pair, oldFar, hk, hside])

include hS hs hfd in
/-- **Every other entry reads no side of the crossing of the pass.** -/
theorem passO_eq_of_ne {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1)
    (hb : i ≠ r.passB k) (hk : i ≠ k) : KFree κ (faceItems f i) := by
  intro it hit ⟨hκ, hsome⟩
  rcases kside_cases hS hs hfd hff hi hit hκ hsome with ⟨h, -⟩ | ⟨h, -⟩
  · exact hb h
  · exact hk h

include hS hs hfd in
/-- **The entry of `b`** ends with the near side, and reads no other side there unless `b = k`. -/
theorem passO_b {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) (hb : r.passB k ∈ f.1) :
    ∃ l, faceItems f (r.passB k) = l ++ [oldNear κ p] ∧ (r.passB k ≠ k → KFree κ l) := by
  obtain ⟨fA, hfA, hbA, lA, hlA⟩ := hs.near κ p inv hfd
  have hfe : f = fA := face_unique hS hff hfA hb hbA
  subst hfe
  refine ⟨lA, by rw [hlA]; rfl, fun hbk it hit ⟨hκ, hsome⟩ => ?_⟩
  have hit' : it ∈ faceItems f (r.passB k) := by rw [hlA]; exact List.mem_append_left _ hit
  rcases kside_cases hS hs hfd hff hb hit' hκ hsome with ⟨-, hs'⟩ | ⟨h, -⟩
  · have hnd := entry_nodup hS hff hb
    rw [hlA, List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_map_of_mem hit) _ (List.mem_singleton_self _)
      (by simp [RItem.pair, oldNear, hκ, hs'])
  · exact hbk h

include hS hs hfd in
/-- **The entry of `k`** reads the far side after the items of the stretch, and no other side there unless
`b = k`. -/
theorem passO_k {f : List ℕ × List (List RItem) × ℕ} (hff : f ∈ r.faces) (hk : k ∈ f.1) :
    ∃ l, faceItems f k = (faceItems f k).take (r.passNR k) ++ oldFar κ p :: l ∧
      KFree κ ((faceItems f k).take (r.passNR k)) ∧ (r.passB k ≠ k → KFree κ l) := by
  obtain ⟨fC, hfC, hkC, lC, hlC⟩ := hs.far κ p inv hfd
  have hfe : f = fC := face_unique hS hff hfC hk hkC
  subst hfe
  have he : faceItems f k = (faceItems f k).take (r.passNR k) ++ oldFar κ p :: lC := by
    conv_lhs => rw [← List.take_append_drop (r.passNR k) (faceItems f k)]
    rw [hlC]; rfl
  have hnd := entry_nodup hS hff hk
  rw [he, List.map_append, List.nodup_append] at hnd
  refine ⟨lC, he, fun it hit ⟨hκ, hsome⟩ => ?_, fun hbk it hit ⟨hκ, hsome⟩ => ?_⟩
  · rw [take_stretch hS hff hk] at hit
    obtain ⟨-, -, -, -, -, -, -, -, hkey, -⟩ := passWs_facts hS hs
    obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
    refine passKey_not_stretch hS hs t.2 ?_ (hkey κ p inv hfd ▸ hκ ▸ RTree.key_mem_ritems t.2 it hit)
    cases hl : r.stretches.lookup (r.graph.R k) with
    | none => simp [hl] at ht
    | some l =>
      simp only [hl, Option.getD_some] at ht
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
      simp only [Record.stretchTrees, List.mem_flatMap, List.mem_map]
      exact ⟨(r.graph.R k, l), by rw [e]; simp, t, ht, rfl⟩
  · have hit' : it ∈ faceItems f k := by rw [he]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hit)
    rcases kside_cases hS hs hfd hff hk hit' hκ hsome with ⟨h, -⟩ | ⟨-, hs'⟩
    · exact hbk h.symm
    · have hnd2 := hnd.2.1
      rw [List.map_cons, List.nodup_cons] at hnd2
      exact hnd2.1 (by
        have : it.pair = (oldFar κ p).pair := by simp [RItem.pair, oldFar, hκ, hs']
        rw [← this]; exact List.mem_map_of_mem hit)

end Old

end SymPlGH.Paper.Section14Record
