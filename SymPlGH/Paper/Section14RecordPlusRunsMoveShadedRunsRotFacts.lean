module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsHead
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRot

/-!
# The two rotations keep the facts of the row (Lemma 14.40)

A record over the same program, expressions and trees as a record with the facts of the row, whose faces read
permutations of the old readings, read the strings of their items and are covered, has the facts of the row
(`Record.wrapFacts_of_faces`). So the record after the two rotations of the pipeline has them
(`Record.sbRot_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem flatMap_perm_of_getD {α β : Type} (g : α → List β) (d : α) :
    ∀ (L L' : List α), L'.length = L.length → (∀ i < L.length, (g (L'.getD i d)).Perm (g (L.getD i d))) →
      (L'.flatMap g).Perm (L.flatMap g)
  | [], [], _, _ => List.Perm.refl _
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: L, a' :: L', h, hp => by
    simp only [List.flatMap_cons]
    refine List.Perm.append (by simpa using hp 0 (by simp)) (flatMap_perm_of_getD g d L L' (by simpa using h)
      fun i hi => by simpa using hp (i + 1) (by simp; omega))

theorem flatMap_perm_pointwise {α β : Type} (g h : α → List β) (hgh : ∀ a, (g a).Perm (h a)) :
    ∀ L : List α, (L.flatMap g).Perm (L.flatMap h)
  | [] => List.Perm.refl _
  | a :: L => by simp only [List.flatMap_cons]; exact (hgh a).append (flatMap_perm_pointwise g h hgh L)

/-- **The items of a record with permuted readings** are those of the old record, in another order. -/
theorem Record.allItems_perm_of_faces {s s' : Record} (hlen : s'.faces.length = s.faces.length)
    (hperm : ∀ f, (Record.faceReading (s'.faces.getD f ([], [], 0))).Perm
      (Record.faceReading (s.faces.getD f ([], [], 0)))) : s'.allItems.Perm s.allItems := by
  have e : ∀ t : Record, t.allItems.Perm (t.faces.flatMap fun f => Record.faceReading f) := fun t =>
    flatMap_perm_pointwise _ _ (fun f => (faceReading_perm f).symm) t.faces
  refine (e s').trans (List.Perm.trans ?_ (e s).symm)
  exact flatMap_perm_of_getD _ ([], [], 0) _ _ hlen fun i _ => hperm i

/-- **A record with permuted readings, reading the strings of its items and covered, has the facts of the row.** -/
theorem Record.wrapFacts_of_faces {s s' : Record} (F : Record.WrapFacts Cat K s) (hp : s'.program = s.program)
    (he : s'.exprs = s.exprs) (hvt : s'.vertexTrees = s.vertexTrees) (hst : s'.stretches = s.stretches)
    (hlen : s'.faces.length = s.faces.length)
    (hperm : ∀ f, (Record.faceReading (s'.faces.getD f ([], [], 0))).Perm
      (Record.faceReading (s.faces.getD f ([], [], 0))))
    (hwords : ∀ f < s'.faces.length, ∃ t, s'.exprLegs K (Record.faceContent s' f) = some ([], t) ∧
      itemsWord s'.program t = (Record.faceReading (s'.faces.getD f ([], [], 0))).flatMap s'.itemWord)
    (hfc : FaceCover Cat K s') : Record.WrapFacts Cat K s' := by
  have htr : s'.trees = s.trees := by unfold Record.trees; rw [hvt, hst]
  have hall : s'.allItems.Perm s.allItems := by
    have e : ∀ t : Record, t.allItems.Perm (t.faces.flatMap fun f => Record.faceReading f) := fun t =>
      flatMap_perm_pointwise _ _ (fun f => (faceReading_perm f).symm) t.faces
    refine (e s').trans (List.Perm.trans ?_ (e s).symm)
    exact flatMap_perm_of_getD _ ([], [], 0) _ _ hlen fun i _ => hperm i
  refine ⟨by rw [hp]; exact F.backward, by rw [he, hp]; exact F.exprsBelow, wellTyped_congr_wlp hp he F.typed,
    by unfold Record.Covered; rw [he, hp]; exact F.covered, hwords, (hall.map _).nodup_iff.mpr F.keyed,
    fun κ p h => ?_, fun κ p d h => ?_, hfc⟩
  · have h' : (κ, p) ∈ Record.crossingItems s := by unfold Record.crossingItems at h ⊢; rwa [htr] at h
    rw [hp]; exact F.crossLt κ p h'
  · have h' : (κ, p, d) ∈ Record.readoutItems s := by unfold Record.readoutItems at h ⊢; rwa [htr] at h
    rw [hp]; exact F.readLt κ p d h'

section Rot

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

include Cat in
/-- **The target items of the contents at the start of the row are items of the program before the move.** -/
theorem Record.sbRrE_legs_in (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hK : K.DetachedLocal) {i : ℕ} (hi : i < r.faces.length) {ta : List Item}
    (hl : (r.sbRrE d ops).exprLegs K (Record.faceContent (r.sbRrE d ops) i) = some ([], ta)) :
    ∀ it ∈ ta, it.InProgram r.program := by
  set f := r.faces.getD i ([], [], 0) with hf
  have hm : f ∈ r.faces := by rw [hf, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  obtain ⟨its, hl', -⟩ := hI.contentItems f hm
  have hc : f.2.2 < r.exprs.length := Record.exprLegs_lt hl'
  have hEr : r.Extends (r.sbF d ops) := Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS
  have hEs : r.Extends (r.sbRrE d ops) := ⟨hEr.program, hEr.exprs⟩
  have hcontent : Record.faceContent (r.sbRrE d ops) i = f.2.2 := by
    rw [Record.sbRrE_content]; rfl
  rw [hcontent, exprLegs_extend hK hEs hI.backward hI.exprsBelow (itemsOn_of_wellTyped hI.typed) _ hc] at hl
  intro it hit
  exact Record.exprLegs_inProgram K r hI.typed _ _ hl it (List.mem_append_right _ hit)

/-- **The two rotations of the pipeline from the start of the row keep the runs and the facts of the row**, and
every property that the rotations of a content keep; the faces across the bigon stay tracked, their target items
items of the program before the move. -/
theorem Record.sbRot_facts (Q : Record → Prop)
    (hQ : ∀ {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}, Record.RotContent Cat K s V fi Y C →
      V = { s with faces := V.faces } → Q s → Q V)
    (hI : RunInv K r) (h : SBShape r d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hK : K.DetachedLocal) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (F : Record.WrapFacts Cat K (r.sbRrE d ops)) (hQs : Q (r.sbRrE d ops)) :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r.sbRrE d ops :: rs) ∧
      Record.WrapFacts Cat K (rs.getLastD (r.sbRrE d ops)) ∧
      Record.faceReading ((rs.getLastD (r.sbRrE d ops)).faces.getD (r.sbI₁ d) ([], [], 0)) =
        (r.sbY₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
          (r.sbRot₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ∧
      Record.faceReading ((rs.getLastD (r.sbRrE d ops)).faces.getD (r.sbI₂ d) ([], [], 0)) =
        ((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
          (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++
          (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ∧
      Record.faceContent (rs.getLastD (r.sbRrE d ops)) (r.sbI₁ d) = (r.sbPr₂ d ops).contentOf 0 ∧
      Record.faceContent (rs.getLastD (r.sbRrE d ops)) (r.sbI₂ d) = (r.sbPr₂ d ops).contentOf 1 ∧
      (rs.getLastD (r.sbRrE d ops)).program = (r.sbF d ops).program ∧
      (rs.getLastD (r.sbRrE d ops)).exprs = (r.sbF d ops).exprs ∧
      (rs.getLastD (r.sbRrE d ops)).vertexTrees = (r.sbRr d ops).vertexTrees ∧
      (rs.getLastD (r.sbRrE d ops)).stretches = r.stretches ∧
      (rs.getLastD (r.sbRrE d ops)).faces.length = r.faces.length ∧
      (∀ f, f ≠ r.sbI₁ d → f ≠ r.sbI₂ d →
        (rs.getLastD (r.sbRrE d ops)).faces.getD f ([], [], 0) = (r.sbRrE d ops).faces.getD f ([], [], 0)) ∧
      Q (rs.getLastD (r.sbRrE d ops)) ∧
      ∃ ta₁ ta₂ : List Item,
        Record.FaceTrack K (rs.getLastD (r.sbRrE d ops)) (r.sbI₁ d)
          ((r.sbY₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
            (r.sbRot₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta₁ ∧
        Record.FaceTrack K (rs.getLastD (r.sbRrE d ops)) (r.sbI₂ d)
          (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
            (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++
            (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta₂ ∧
        (∀ it ∈ ta₁, it.InProgram r.program) ∧ (∀ it ∈ ta₂, it.InProgram r.program) ∧
        (∀ it ∈ (rs.getLastD (r.sbRrE d ops)).allItems, it.key < 2 * r.sbKeyBound) ∧
        ∀ f, ((rs.getLastD (r.sbRrE d ops)).faces.getD f ([], [], 0)).1 =
          ((r.sbRrE d ops).faces.getD f ([], [], 0)).1 := by
  set rl := relabel r.sbKeyBound (r.sbRrKeys d) with hrl
  obtain ⟨ta₁, ht₁⟩ := Record.sbRrE_track₁ (Cat := Cat) ops hI h hfs hFS hK
  obtain ⟨ta₂, ht₂⟩ := Record.sbRrE_track₂ (Cat := Cat) ops hI h hfs hFS hK
  have hio : ∀ it ∈ r.allItems, (r.sbRrE d ops).itemOf (rl it) = r.itemOf it := fun it hit => by
    rw [Record.sbRrE_itemOf]; exact Record.sbRr_itemOf hI h ops hit
  obtain ⟨rs, ta₁', ta₂', hch, hfc, htr₁, htr₂, hc₁, hc₂, hp, he, hv, hs, hl, ho, hQ₂, hpe₁, hpe₂, hdarts⟩ :=
    Record.sbRot_links (Cat := Cat) ops Q hQ hI hfs hFS hWL hOW (s := r.sbRrE d ops) rfl rfl F.typed F.covered hio
      (by rw [Record.sbRrE_content]; rfl) (by rw [Record.sbRrE_content]; rfl) ht₁ ht₂ F.cover hQs
  have hin₁ := Record.sbRrE_legs_in (Cat := Cat) ops hI hfs hFS hK hFS.i₁_lt ht₁.legs
  have hin₂ := Record.sbRrE_legs_in (Cat := Cat) ops hI hfs hFS hK hFS.i₂_lt ht₂.legs
  set s₂ := rs.getLastD (r.sbRrE d ops) with hs₂
  have hne : r.sbI₁ d ≠ r.sbI₂ d := hFS.ne
  have hlen₀ : (r.sbRrE d ops).faces.length = r.faces.length := by rw [Record.sbRrE_faces, List.length_map]
  have hpermF : ∀ f, (Record.faceReading (s₂.faces.getD f ([], [], 0))).Perm
      (Record.faceReading ((r.sbRrE d ops).faces.getD f ([], [], 0))) := by
    intro f
    by_cases h₁ : f = r.sbI₁ d
    · subst h₁
      rw [htr₁.reading, ht₁.reading]; exact List.perm_append_comm
    · by_cases h₂ : f = r.sbI₂ d
      · subst h₂
        rw [htr₂.reading, ht₂.reading]
        exact List.perm_append_comm
      · rw [ho f h₁ h₂]
  have hkeys : ∀ it ∈ s₂.allItems, it.key < 2 * r.sbKeyBound := by
    intro it hit
    have hit' := (Record.allItems_perm_of_faces hl hpermF).subset hit
    have e : (r.sbRrE d ops).allItems = r.allItems.map rl := by
      unfold Record.allItems
      rw [Record.sbRrE_faces, List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun f _ => ?_
      rw [List.map_flatten]
    rw [e] at hit'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit'
    exact relabel_key_lt (key_lt_of_allItems' hx)
  refine ⟨rs, hch, ?_, htr₁.reading, htr₂.reading, hc₁, hc₂, hp, he, hv, hs, by rw [hl, hlen₀], ho, hQ₂,
    ta₁', ta₂', htr₁, htr₂, fun it hit => hin₁ it (hpe₁.subset hit), fun it hit => hin₂ it (hpe₂.subset hit), hkeys, hdarts⟩
  refine Record.wrapFacts_of_faces F hp he hv hs hl hpermF (fun f hf => ?_) hfc
  · by_cases h₁ : f = r.sbI₁ d
    · subst h₁; exact ⟨_, htr₁.legs, by rw [htr₁.reading]; exact htr₁.words⟩
    · by_cases h₂ : f = r.sbI₂ d
      · subst h₂; exact ⟨_, htr₂.legs, by rw [htr₂.reading]; exact htr₂.words⟩
      · rw [hl] at hf
        obtain ⟨t, ht, hw⟩ := F.words f hf
        refine ⟨t, ?_, ?_⟩
        · have e : Record.faceContent s₂ f = Record.faceContent (r.sbRrE d ops) f := by
            unfold Record.faceContent; rw [ho f h₁ h₂]
          rw [e, exprLegs_congr hp he]; exact ht
        · rw [ho f h₁ h₂, hp, Record.itemWord_congr_trees hp hv hs]; exact hw

end Rot

end SymPlGH.Paper.Section14Record
