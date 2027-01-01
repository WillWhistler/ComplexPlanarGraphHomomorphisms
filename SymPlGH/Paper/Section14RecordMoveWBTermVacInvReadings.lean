module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvKeys

/-!
# The unshaded bigon on records: the readings after the joined crossing (Theorem 14.10, `The content`)

After `Record.vacTrees` the faces have their darts, contents and numbers of entries; a face other than the disk and
the face beyond is unchanged; the reading `A n` of the disk (`n` the near side of the crossing above the leaf, if
any) becomes `A n'`, `n'` the near side of the joined crossing; the reading `Y₁ g B` of the face beyond (`g` the far
side of the crossing above the leaf, if any; `Y₁` and `g B` the two parts of `Record.vacSplit`) becomes `Y₁ g' B`
(`vac_readings`). The items of `A`, `Y₁` and `B` have neither the key of the old crossing nor the new key.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The record facts at the bigon** that the invariants of the vacuum step use: the invariants between the
stages, the readings at the bigon, the shapes of the two vertex trees with the corner leaf `kb` of the deleted `Q`,
and the tree of `φ i` a tree of a vertex, the roots distinct, with distinct corner names. -/
structure VacCtx (K : RecordKit) (letters : List ℕ) (r : Record) (i kb kz : ℕ) (ps : StripStack) : Prop where
  stage : StageInv K letters r
  site : VacSite r i
  shape : VisitShape r i (r.graph.vacPhi i) kb kz ps
  kb_eq : kb = r.vacCorner i
  root : r.graph.vacPhi i ∈ r.vertexTrees.map Prod.fst
  roots : (r.vertexTrees.map Prod.fst).Nodup
  corners : (r.wbTreeAt (r.graph.vacPhi i)).cornerNames.Nodup

/-- The near side of the joined crossing. -/
def Record.vacNear (r : Record) (i : ℕ) : RItem := ⟨r.vacFreshKey, some false, vacNode r.program.length (r.vacCross i)⟩

/-- The far side of the joined crossing. -/
def Record.vacFar (r : Record) (i : ℕ) : RItem := ⟨r.vacFreshKey, some true, vacNode r.program.length (r.vacCross i)⟩

/-- The near side of the crossing above the leaf, if any. -/
def Record.vacOldNear (r : Record) (i : ℕ) : List RItem :=
  ((r.vacCross i).map fun x => (⟨x.1, some false, x.2.1⟩ : RItem)).toList

/-- The far side of the crossing above the leaf, if any. -/
def Record.vacOldFar (r : Record) (i : ℕ) : List RItem :=
  ((r.vacCross i).map fun x => (⟨x.1, some true, x.2.1⟩ : RItem)).toList

/-- An item of the old record away from the joined crossing: neither the new key nor that of the old crossing. -/
def Record.VacAway (r : Record) (i : ℕ) (it : RItem) : Prop := it.key ≠ r.vacFreshKey ∧ ∀ x ∈ r.vacCross i, it.key ≠ x.1

mutual
theorem RTree.crossAt_key_mem {k : ℕ} : ∀ {t : RTree} {x : ℕ × ℕ × Bool}, t.crossAt k = some x → x.1 ∈ t.crossingKeys
  | .equality cs, x, hx => RForest.crossAt_key_mem (t := cs) hx
  | .crossing key p inv c, x, hx => by
      simp only [RTree.crossAt] at hx
      split at hx
      · simp only [Option.some.injEq] at hx; subst hx; simp [RTree.crossingKeys]
      · simp only [RTree.crossingKeys]; exact List.mem_cons_of_mem _ (RTree.crossAt_key_mem hx)
  | .readout _ _ _ _, _, hx => by simp [RTree.crossAt] at hx
  | .corner _, _, hx => by simp [RTree.crossAt] at hx

theorem RForest.crossAt_key_mem {k : ℕ} : ∀ {t : RForest} {x : ℕ × ℕ × Bool}, t.crossAt k = some x →
    x.1 ∈ t.crossingKeys
  | .nil, _, hx => by simp [RForest.crossAt] at hx
  | .cons t rest, x, hx => by
      simp only [RForest.crossAt] at hx
      simp only [RForest.crossingKeys, List.mem_append]
      split at hx
      · next y hy => simp only [Option.some.injEq] at hx; subst hx; exact Or.inl (RTree.crossAt_key_mem hy)
      · exact Or.inr (RForest.crossAt_key_mem hx)
end

theorem wbTreeAt_mem_trees {r : Record} {φ : ℕ} (hroot : φ ∈ r.vertexTrees.map Prod.fst)
    (hnd : (r.vertexTrees.map Prod.fst).Nodup) : r.wbTreeAt φ ∈ r.trees := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hroot
  rw [Record.wbTreeAt_eq hnd hw]
  exact List.mem_append_left _ (List.mem_map_of_mem hw)

/-- The key of the crossing above the leaf is a crossing key and not a readout key. -/
theorem vacCross_key {K : RecordKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}
    (C : VacCtx K letters r i kb kz ps) {x : ℕ × ℕ × Bool} (hx : r.vacCross i = some x) :
    x.1 ∈ r.crossingKeys ∧ x.1 ∉ r.readoutKeys := by
  have hm : x.1 ∈ r.crossingKeys :=
    List.mem_flatMap.mpr ⟨_, wbTreeAt_mem_trees C.root C.roots, RTree.crossAt_key_mem hx⟩
  exact ⟨hm, Record.crossing_not_readout C.stage.keysNodup hm⟩

/-- A dart lies in one face only. -/
theorem vac_dart_face_eq {r : Record} (hnd : (r.faces.flatMap Prod.fst).Nodup) {k l : ℕ} (hk : k < r.faces.length)
    (hl : l < r.faces.length) {x : ℕ} (hx : x ∈ r.faces[k].1) (hy : x ∈ r.faces[l].1) : k = l := by
  have hp := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hnd).2
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hp k l hk hl hlt hx hy
  · exact hp l k hl hk hlt hy hx

theorem vacInsert_parts (r : Record) (i κQ pQ : ℕ) (f : List ℕ × List (List RItem) × ℕ) :
    (vacInsert r i κQ pQ f).1 = f.1 ∧ (vacInsert r i κQ pQ f).2.2 = f.2.2 ∧
      (vacInsert r i κQ pQ f).2.1.length = f.2.1.length := by
  unfold vacInsert
  dsimp only
  split_ifs <;> simp

theorem vacInsert_of_not_mem (r : Record) (i κQ pQ : ℕ) {f : List ℕ × List (List RItem) × ℕ}
    (h₁ : r.graph.vacPhi i ∉ f.1) (h₂ : r.graph.vacBeyond i ∉ f.1) : vacInsert r i κQ pQ f = f := by
  unfold vacInsert
  simp [h₁, h₂]

theorem modify_snoc_reading (E : List (List RItem)) (j : ℕ) (x : RItem) (hj : j < E.length)
    (h : (E.take j).flatten = []) : (E.modify j (· ++ [x])).reverse.flatten = E.reverse.flatten ++ [x] := by
  obtain ⟨P, l, Q, hE, hP⟩ : ∃ P l Q, E = P ++ l :: Q ∧ P.length = j :=
    ⟨E.take j, E[j], E.drop (j + 1), by simp, by simp; omega⟩
  subst hE
  have hP0 : P.flatten = [] := by
    rw [← hP, List.take_left'] at h
    · exact h
    · rfl
  rw [← hP, modify_at_length]
  have hPr : P.reverse.flatten = [] := by
    rw [List.flatten_eq_nil_iff] at hP0 ⊢
    intro l hl; exact hP0 l (List.mem_reverse.mp hl)
  simp [List.reverse_append, hPr]

theorem getD_map_self {α : Type} (g : α → α) (l : List α) (d : α) (hd : g d = d) (k : ℕ) :
    (l.map g).getD k d = g (l.getD k d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp [hd]

/-- **The readings after the joined crossing.** -/
theorem vac_readings {K : RecordKit} {letters : List ℕ} {r : Record} {i kb kz : ℕ} {ps : StripStack}
    (C : VacCtx K letters r i kb kz ps) (M : Letter) :
    (r.vacTrees i M).faces.length = r.faces.length ∧
    (∀ k, ((r.vacTrees i M).faces.getD k ([], [], 0)).1 = (r.faces.getD k ([], [], 0)).1 ∧
      ((r.vacTrees i M).faces.getD k ([], [], 0)).2.2 = (r.faces.getD k ([], [], 0)).2.2 ∧
      ((r.vacTrees i M).faces.getD k ([], [], 0)).2.1.length = (r.faces.getD k ([], [], 0)).2.1.length) ∧
    (∀ k < r.faces.length, k ≠ r.vacFaceIdx i → k ≠ r.vacFaceIdx (r.graph.vacKb i) →
      (r.vacTrees i M).faces.getD k ([], [], 0) = r.faces.getD k ([], [], 0) ∧
      ∀ it ∈ Record.faceReading (r.faces.getD k ([], [], 0)), r.VacAway i it) ∧
    (∃ A, Record.faceReading (r.faces.getD (r.vacFaceIdx i) ([], [], 0)) = A ++ r.vacOldNear i ∧
      Record.faceReading ((r.vacTrees i M).faces.getD (r.vacFaceIdx i) ([], [], 0)) = A ++ [r.vacNear i] ∧
      ∀ it ∈ A, r.VacAway i it) ∧
    (∃ B, (r.vacSplit i M).2 = r.vacOldFar i ++ B ∧
      Record.faceReading (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
        (r.vacSplit i M).1 ++ r.vacOldFar i ++ B ∧
      Record.faceReading ((r.vacTrees i M).faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)) =
        (r.vacSplit i M).1 ++ r.vacFar i :: B ∧
      ∀ it ∈ (r.vacSplit i M).1 ++ B, r.VacAway i it) := by
  set fi := r.vacFaceIdx i with hfi_def
  set fj := r.vacFaceIdx (r.graph.vacKb i) with hfj_def
  have hS := C.stage
  have hfi : fi < r.faces.length := C.site.fi_lt
  have hfj : fj < r.faces.length := C.site.fj_lt
  have hne : fi ≠ fj := C.site.ne
  have gi : r.faces.getD fi ([], [], 0) = r.faces[fi] := List.getD_eq_getElem _ _ hfi
  have gj : r.faces.getD fj ([], [], 0) = r.faces[fj] := List.getD_eq_getElem _ _ hfj
  have hfresh : ∀ k (hk : k < r.faces.length), ∀ it ∈ Record.faceReading r.faces[k], it.key ≠ r.vacFreshKey :=
    fun k hk it hit => Nat.ne_of_lt (Record.item_lt_vacFreshKey (List.getElem_mem hk) ((faceReading_mem_iff _ _).mp hit))
  rcases Option.eq_none_or_eq_some (r.vacCross i) with hc | ⟨⟨κ, p, inv⟩, hc⟩
  · -- no crossing above the leaf
    have hfaces : (r.vacTrees i M).faces = r.faces.map (vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i))) := by
      simp only [Record.vacTrees, hc]
    have hd : vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) ([], [], 0) = ([], [], 0) :=
      vacInsert_of_not_mem _ _ _ _ (by simp) (by simp)
    have hget : ∀ k, (r.vacTrees i M).faces.getD k ([], [], 0) =
        vacInsert r i r.vacFreshKey (vacNode r.program.length (r.vacCross i)) (r.faces.getD k ([], [], 0)) := fun k => by
      rw [hfaces, getD_map_self _ _ _ hd]
    obtain ⟨hφ, hφe⟩ := C.site.phi hc
    have hvb := C.site.beyond hc
    rw [gi] at hφ hφe; rw [gj] at hvb
    have hnd := hS.facesNodup.1
    have hφk : ∀ k (hk : k < r.faces.length), k ≠ fi → r.graph.vacPhi i ∉ r.faces[k].1 :=
      fun k hk hki h => hki (vac_dart_face_eq hnd hk hfi h hφ)
    have hvk : ∀ k (hk : k < r.faces.length), k ≠ fj → r.graph.vacBeyond i ∉ r.faces[k].1 :=
      fun k hk hkj h => hkj (vac_dart_face_eq hnd hk hfj h hvb)
    have away : ∀ k (hk : k < r.faces.length), ∀ it ∈ Record.faceReading r.faces[k], r.VacAway i it :=
      fun k hk it hit => ⟨hfresh k hk it hit, by simp [hc]⟩
    have eNear : r.vacOldNear i = [] := by simp [Record.vacOldNear, hc]
    have eFar : r.vacOldFar i = [] := by simp [Record.vacOldFar, hc]
    refine ⟨by rw [hfaces, List.length_map], fun k => by rw [hget]; exact vacInsert_parts _ _ _ _ _,
      fun k hk hki hkj => ⟨?_, fun it hit => away k hk it (by rwa [List.getD_eq_getElem _ _ hk] at hit)⟩, ?_, ?_⟩
    · rw [hget, List.getD_eq_getElem _ _ hk]
      exact vacInsert_of_not_mem _ _ _ _ (hφk k hk hki) (hvk k hk hkj)
    · refine ⟨Record.faceReading r.faces[fi], by rw [gi, eNear, List.append_nil], ?_, fun it hit => away fi hfi it hit⟩
      rw [hget, gi]
      have hvi : r.graph.vacBeyond i ∉ r.faces[fi].1 := hvk fi hfi hne
      have hlen := hS.facesNodup.2.2 _ (List.getElem_mem hfi)
      unfold vacInsert
      simp only [hφ, ↓reduceIte, hvi]
      exact modify_snoc_reading _ _ _ (by rw [hlen]; exact List.idxOf_lt_length_of_mem hφ) hφe
    · have hφj : r.graph.vacPhi i ∉ r.faces[fj].1 := hφk fj hfj hne.symm
      obtain ⟨A, B, h₁, h₂, h₃⟩ := vacSplit_none (M := M) hc hfj hφj hvb (hS.facesNodup.2.2 _ (List.getElem_mem hfj))
        (hfresh fj hfj)
      refine ⟨B, by rw [h₂, eFar, List.nil_append], by rw [gj, h₁, h₂, eFar, List.append_nil], by rw [h₃, h₂]; rfl,
        fun it hit => away fj hfj it ?_⟩
      rw [h₂] at hit; rw [h₁]; exact hit
  · -- the crossing `κ` above the leaf
    obtain ⟨-, hκr⟩ := vacCross_key C hc
    have hfaces : (r.vacTrees i M).faces = r.faces.map fun f =>
        (f.1, f.2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))), f.2.2) := by
      simp only [Record.vacTrees, hc]
    have hget : ∀ k, (r.vacTrees i M).faces.getD k ([], [], 0) =
        ((r.faces.getD k ([], [], 0)).1, (r.faces.getD k ([], [], 0)).2.1.map
          (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))),
          (r.faces.getD k ([], [], 0)).2.2) := fun k => by
      rw [hfaces, getD_map_self _ _ _ (by simp)]
    obtain ⟨A, hA⟩ := C.site.near κ p inv hc
    obtain ⟨B₁, B₂, hB⟩ := C.site.far κ p inv hc
    rw [gi] at hA; rw [gj] at hB
    obtain ⟨kA, kB, kO⟩ := vac_keys hS.keyed hκr hfi hfj hne hA rfl hB rfl
    have eNear : r.vacOldNear i = [⟨κ, some false, p⟩] := by simp [Record.vacOldNear, hc]
    have eFar : r.vacOldFar i = [⟨κ, some true, p⟩] := by simp [Record.vacOldFar, hc]
    have awayOf : ∀ k (hk : k < r.faces.length), ∀ it ∈ Record.faceReading r.faces[k], it.key ≠ κ → r.VacAway i it :=
      fun k hk it hit hκ => ⟨hfresh k hk it hit, by rw [hc]; intro x hx; cases hx; exact hκ⟩
    have hAin : ∀ it ∈ A, it ∈ Record.faceReading r.faces[fi] := fun it h => by rw [hA]; exact List.mem_append_left _ h
    obtain ⟨hs₁, hs₂⟩ := vacSplit_cross (M := M) hc (A := B₁) (B := B₂) (by rw [gj]; exact hB)
      (fun it h => ⟨kB it (List.mem_append_left _ h), hfresh fj hfj it (by rw [hB]; exact List.mem_append_left _ h)⟩)
      (fun it h => kB it (List.mem_append_right _ h))
    refine ⟨by rw [hfaces, List.length_map], fun k => by rw [hget]; simp, fun k hk hki hkj => ⟨?_, fun it hit => ?_⟩,
      ⟨A, by rw [gi, hA, eNear], ?_, fun it h => awayOf fi hfi it (hAin it h) (kA it h)⟩,
      ⟨B₂, by rw [hs₁, eFar]; rfl, by rw [gj, hB, hs₁, eFar]; simp, by rw [hs₂, hs₁]; rfl, fun it h => ?_⟩⟩
    · rw [hget, List.getD_eq_getElem _ _ hk]
      have e : r.faces[k].2.1.map (List.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i)))) =
          r.faces[k].2.1 := by
        refine (List.map_congr_left fun l hl => ?_).trans (List.map_id _)
        refine (List.map_congr_left fun it hit => ?_).trans (List.map_id _)
        have : it ∈ Record.faceReading r.faces[k] := (faceReading_mem_iff _ _).mpr (List.mem_flatten.mpr ⟨l, hl, hit⟩)
        simp [RItem.vacRename, kO k hk hki hkj it this]
      rw [e]
    · rw [List.getD_eq_getElem _ _ hk] at hit
      exact awayOf k hk it hit (kO k hk hki hkj it hit)
    · rw [hget, gi, faceReading_mapItems, hA]
      have e : A.map (RItem.vacRename κ r.vacFreshKey (vacNode r.program.length (r.vacCross i))) = A :=
        (List.map_congr_left fun it hit => by simp [RItem.vacRename, kA it hit]).trans (List.map_id _)
      simp [e, RItem.vacRename, Record.vacNear]
    · rw [hs₁] at h
      have hk : it.key ≠ κ := kB it (by
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h)
      refine awayOf fj hfj it ?_ hk
      rw [hB]
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

end SymPlGH.Paper.Section14Record
