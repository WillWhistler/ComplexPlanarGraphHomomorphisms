module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacTrackDefs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddDisk

/-!
# The records of the addition of the vacuum step (Theorem 14.10, Lemma 14.40)

The record after the first rotation (`Record.vacTrackY₁`) and the record after the addition (`Record.vacTrack₃`)
have the program and the expressions of the record after the vacuum step, whose expressions hold the nodes of the
emitted vector of the disk after the old expressions (`Record.vacAdd_diskNodes`); the faces of the first are those of
the record before the step, the content of the face beyond rotated; the faces of the second are given place by place
(`Record.vacTrack₃_face`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

section Facts

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i : ℕ} {N : ℕ} {fm fm₂ : BVForm}

theorem Record.vacTrack₃_program : (r.vacTrack₃ ops i N fm fm₂).program = (r.vacFull ops i).program := rfl

theorem Record.vacTrack₃_exprs : (r.vacTrack₃ ops i N fm fm₂).exprs = (r.vacFull ops i).exprs := rfl

theorem Record.vacTrack₃_length : (r.vacTrack₃ ops i N fm fm₂).faces.length = r.faces.length := by
  show (r.faces.mapIdx _).length = _; simp

theorem Record.vacTrack₃_face {k : ℕ} (hk : k < r.faces.length) :
    (r.vacTrack₃ ops i N fm fm₂).faces.getD k ([], [], 0) = r.vacFace₃ ops i N fm fm₂ k (r.faces.getD k ([], [], 0)) := by
  show (r.faces.mapIdx (r.vacFace₃ ops i N fm fm₂)).getD k ([], [], 0) = _
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_mapIdx, ← List.getD_eq_getElem _ _ hk]

theorem Record.vacTrackY₁_program : (r.vacTrackY₁ ops i N fm fm₂).program = (r.vacFull ops i).program := by
  unfold Record.vacTrackY₁; split_ifs <;> rfl

theorem Record.vacTrackY₁_exprs : (r.vacTrackY₁ ops i N fm fm₂).exprs = (r.vacFull ops i).exprs := by
  unfold Record.vacTrackY₁; split_ifs <;> rfl

theorem Record.vacTrackY₁_length : (r.vacTrackY₁ ops i N fm fm₂).faces.length = r.faces.length := by
  unfold Record.vacTrackY₁; split_ifs
  · rfl
  · simp [Record.rotWrap, Record.withPEOf]

/-- The content of the face beyond after the first rotation. -/
def Record.vacC₁ (r : Record) (i N : ℕ) (fm fm₂ : BVForm) : ℕ :=
  if (r.vacSplit i (K.wire N)).1 = [] then fm₂.node else (vacRotStep ops r (r.vacSplit i (K.wire N)).1 (r.vacDiskRec ops i N fm, fm₂)).2.node

theorem Record.vacTrackY₁_face {k : ℕ} (hk : k < r.faces.length) (hfm₂ : fm₂.node = (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2) :
    (r.vacTrackY₁ ops i N fm fm₂).faces.getD k ([], [], 0) =
      if k = r.vacFaceIdx (r.graph.vacKb i) then
        ((r.faces.getD k ([], [], 0)).1,
          if (r.vacSplit i (K.wire N)).1 = [] then (r.faces.getD k ([], [], 0)).2.1
            else [(r.vacSplit i (K.wire N)).2 ++ (r.vacSplit i (K.wire N)).1],
          r.vacC₁ ops i N fm fm₂)
      else r.faces.getD k ([], [], 0) := by
  unfold Record.vacTrackY₁ Record.vacC₁
  by_cases hY : (r.vacSplit i (K.wire N)).1 = []
  · simp only [hY, if_true]
    by_cases hk' : k = r.vacFaceIdx (r.graph.vacKb i)
    · subst hk'; simp [Record.withPEOf, hfm₂]
    · simp only [hk', if_false]; rfl
  · simp only [hY, if_false]
    by_cases hk' : k = r.vacFaceIdx (r.graph.vacKb i)
    · subst hk'
      simp [Record.rotWrap, Record.withPEOf, List.getD_eq_getElem?_getD, hk]
    · simp [hk', Record.rotWrap, Record.withPEOf, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk')]

end Facts

/-! ## The keys -/

mutual
theorem RTree.vacAddCrossT_keys : ∀ t : RTree, t.crossT.map Prod.fst = t.crossingKeys
  | .equality cs => RForest.vacAddCrossT_keys cs
  | .crossing key p inv c => by simp [RTree.crossT, RTree.crossingKeys, RTree.vacAddCrossT_keys c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.vacAddCrossT_keys : ∀ cs : RForest, cs.crossT.map Prod.fst = cs.crossingKeys
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.crossT, RForest.crossingKeys, RTree.vacAddCrossT_keys t, RForest.vacAddCrossT_keys rest]
end

mutual
theorem RTree.vacAddReadouts_keys : ∀ t : RTree, t.readoutsKND.map Prod.fst = t.readoutKeys
  | .equality cs => RForest.vacAddReadouts_keys cs
  | .crossing _ _ _ c => RTree.vacAddReadouts_keys c
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.vacAddReadouts_keys : ∀ cs : RForest, cs.readoutsKND.map Prod.fst = cs.readoutKeys
  | .nil => rfl
  | .cons t rest => by
    simp [RForest.readoutsKND, RForest.readoutKeys, RTree.vacAddReadouts_keys t, RForest.vacAddReadouts_keys rest]
end

theorem vacAdd_crossingItems_eq (r : Record) :
    Record.crossingItems r = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.1) := by
  unfold Record.crossingItems
  simp [List.map_flatMap, RTree.crossT_kn]

theorem vacAdd_crossingInvs_eq (r : Record) :
    Record.crossingInvs r = (r.trees.flatMap RTree.crossT).map fun c => (c.1, c.2.2) := by
  unfold Record.crossingInvs
  simp [List.map_flatMap, RTree.crossT_ki]

/-- **The keys of the record are below the fresh key.** -/
theorem vacAdd_keys_lt (r : Record) :
    (∀ c ∈ r.trees.flatMap RTree.crossT, c.1 < r.vacFreshKey) ∧
      (∀ x ∈ Record.readoutItems r, x.1 < r.vacFreshKey) ∧
      (∀ k < r.faces.length, ∀ it ∈ Record.faceReading (r.faces.getD k ([], [], 0)), it.key < r.vacFreshKey) := by
  refine ⟨fun c hcm => ?_, fun x hx => ?_, fun k hk it hit => ?_⟩
  · obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hcm
    have h1 : c.1 ∈ t.crossingKeys := by rw [← RTree.vacAddCrossT_keys]; exact List.mem_map_of_mem hct
    exact Record.key_lt_vacFreshKey (List.mem_flatMap.mpr ⟨t, ht, RTree.crossingKeys_sub_keys t _ h1⟩)
  · obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
    have h1 : x.1 ∈ t.readoutKeys := by rw [← RTree.vacAddReadouts_keys]; exact List.mem_map_of_mem hxt
    have h2 : x.1 ∈ r.readoutKeys := List.mem_flatMap.mpr ⟨t, ht, h1⟩
    exact Record.key_lt_vacFreshKey ((flatMap_keys_perm_split r.rtrees).mem_iff.mpr (List.mem_append_right _ h2))
  · have hm : r.faces.getD k ([], [], 0) ∈ r.faces := by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    exact Record.item_lt_vacFreshKey hm ((faceReading_mem_iff _ _).mp hit)

theorem Record.vacKM_ge (r : Record) (i : ℕ) : r.vacFreshKey ≤ r.vacKM i := by
  unfold Record.vacKM; split_ifs <;> omega

/-! ## The crossings and readout leaves of the two records -/

section Cross

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  (r : Record) (i N : ℕ) (fm fm₂ : BVForm)

theorem Record.vacTrackY₁_trees : (r.vacTrackY₁ ops i N fm fm₂).trees = r.trees := by
  unfold Record.vacTrackY₁; split_ifs <;> rfl

theorem Record.vacTrackY₁_cross : Record.crossingItems (r.vacTrackY₁ ops i N fm fm₂) = Record.crossingItems r := by
  unfold Record.crossingItems; rw [Record.vacTrackY₁_trees]

theorem Record.vacTrackY₁_invs : Record.crossingInvs (r.vacTrackY₁ ops i N fm fm₂) = Record.crossingInvs r := by
  unfold Record.crossingInvs; rw [Record.vacTrackY₁_trees]

theorem Record.vacTrackY₁_reads : Record.readoutItems (r.vacTrackY₁ ops i N fm fm₂) = Record.readoutItems r := by
  unfold Record.readoutItems; rw [Record.vacTrackY₁_trees]

theorem Record.vacTrack₃_cross : Record.crossingItems (r.vacTrack₃ ops i N fm fm₂) =
    Record.crossingItems r ++ [(r.vacKM i, r.program.length)] := by
  unfold Record.vacTrack₃
  rw [Record.withState_cross, vacAdd_crossingItems_eq]
  simp [Record.vacState₃]

theorem Record.vacTrack₃_invs : Record.crossingInvs (r.vacTrack₃ ops i N fm fm₂) =
    Record.crossingInvs r ++ [(r.vacKM i, false)] := by
  unfold Record.vacTrack₃
  rw [Record.withState_invs, vacAdd_crossingInvs_eq]
  simp [Record.vacState₃]

theorem Record.vacTrack₃_reads : Record.readoutItems (r.vacTrack₃ ops i N fm fm₂) = Record.readoutItems r := by
  unfold Record.vacTrack₃
  rw [Record.withState_reads]; rfl

theorem vacAdd_cross_lt {κ p : ℕ} (h : (κ, p) ∈ Record.crossingItems r) : κ < r.vacFreshKey := by
  rw [vacAdd_crossingItems_eq] at h
  obtain ⟨c, hc, he⟩ := List.mem_map.mp h
  have := (vacAdd_keys_lt r).1 c hc
  simp only [Prod.mk.injEq] at he; omega

theorem vacAdd_read_lt {κ p d : ℕ} (h : (κ, p, d) ∈ Record.readoutItems r) : κ < r.vacFreshKey :=
  (vacAdd_keys_lt r).2.1 _ h

theorem vacAdd_lookup_ne {κ : ℕ} (hκ : κ ≠ r.vacKM i) :
    (Record.crossingInvs r ++ [(r.vacKM i, false)]).lookup κ = (Record.crossingInvs r).lookup κ := by
  induction Record.crossingInvs r with
  | nil =>
    have : (κ == r.vacKM i) = false := by simpa using hκ
    simp [List.lookup, this]
  | cons a l ih =>
    simp only [List.cons_append, List.lookup]
    split <;> simp_all

/-- **Every old key keeps its sides.** -/
theorem Record.vacAdd_kept {κ : ℕ} (hκ : κ ≠ r.vacKM i) :
    Record.SideAgree (r.vacTrackY₁ ops i N fm fm₂) (r.vacTrack₃ ops i N fm fm₂) κ where
  program := by rw [Record.vacTrack₃_program, Record.vacTrackY₁_program]
  cross p := by
    rw [Record.vacTrack₃_cross, Record.vacTrackY₁_cross, List.mem_append]
    simp [hκ]
  read p d := by rw [Record.vacTrack₃_reads, Record.vacTrackY₁_reads]
  dual c := by
    unfold Record.sideDual
    rw [Record.vacTrack₃_invs, Record.vacTrackY₁_invs, vacAdd_lookup_ne r i hκ]

theorem Record.vacAdd_crossM (p : ℕ) :
    (r.vacKM i, p) ∈ Record.crossingItems (r.vacTrack₃ ops i N fm fm₂) ↔ p = r.program.length := by
  rw [Record.vacTrack₃_cross, List.mem_append]
  constructor
  · rintro (h | h)
    · have := vacAdd_cross_lt r h; have := r.vacKM_ge i; omega
    · simp at h; exact h
  · rintro rfl; simp

theorem Record.vacAdd_freshC (p : ℕ) : (r.vacKM i, p) ∉ Record.crossingItems (r.vacTrackY₁ ops i N fm fm₂) := by
  rw [Record.vacTrackY₁_cross]; intro h
  have := vacAdd_cross_lt r h; have := r.vacKM_ge i; omega

theorem Record.vacAdd_freshR (p d : ℕ) : (r.vacKM i, p, d) ∉ Record.readoutItems (r.vacTrack₃ ops i N fm fm₂) := by
  rw [Record.vacTrack₃_reads]; intro h
  have := vacAdd_read_lt r h; have := r.vacKM_ge i; omega

theorem Record.vacAdd_freshR' (p d : ℕ) : (r.vacKM i, p, d) ∉ Record.readoutItems (r.vacTrackY₁ ops i N fm fm₂) := by
  rw [Record.vacTrackY₁_reads]; intro h
  have := vacAdd_read_lt r h; have := r.vacKM_ge i; omega

end Cross

end SymPlGH.Paper.Section14Record
