module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassTail
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsFlip
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivBareCover

/-!
# The pass by a new crossing has the diagram of a placed cup with its sides exchanged (Theorem 14.10, `Clearing`)

The record `Record.passFlipped`: the record before the pass with the program and the expressions of the pass, the
new crossing `K₀` by `Y` by the inverse passage as a tree of its own, the face `fa` of `k` reading `Ra` with the content
`c'`, the face `fW` of `a`, `b` reading `Rw`, every item at the key `K₀` with its side exchanged. When the readings
and the contents of the record after the pass are those (`Record.PassReadings`), the two records have the same
diagram, the trees listed in another order (`passFlipped_sameDiagramM`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Pass

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-! ## The record of the placed cup with the sides of its crossing exchanged -/

/-- **The record of a placed cup with its crossing, the sides of the crossing exchanged** (the inverse passage). -/
def Record.passFlipped (s : Record) (fa fW : ℕ) (Ra Rw : List RItem) (c' K₀ Y : ℕ) : Record :=
  { s with
    vertexTrees := s.vertexTrees ++ [(0, .crossing K₀ Y true (.equality .nil))]
    faces := ((s.faces.set fa ((s.faces.getD fa ([], [], 0)).1, [Ra], c')).set fW
      ((s.faces.getD fW ([], [], 0)).1, [Rw], (s.faces.getD fW ([], [], 0)).2.2)).map fun f => (f.1, f.2.1.map (List.map (flipItem [K₀])), f.2.2) }

variable {s : Record} {fa fW : ℕ} {Ra Rw : List RItem} {c' K₀ Y : ℕ}

theorem passFlipped_trees : (s.passFlipped fa fW Ra Rw c' K₀ Y).trees =
    s.vertexTrees.map Prod.snd ++ RTree.crossing K₀ Y true (.equality .nil) :: s.stretchTrees := by
  simp [Record.passFlipped, Record.trees_split, Record.stretchTrees]

theorem passFlipped_cross (x : ℕ × ℕ) :
    x ∈ Record.crossingItems (s.passFlipped fa fW Ra Rw c' K₀ Y) ↔ x = (K₀, Y) ∨ x ∈ Record.crossingItems s := by
  unfold Record.crossingItems
  rw [passFlipped_trees, Record.trees_split]
  simp only [List.flatMap_append, List.flatMap_cons, List.mem_append, RTree.crossingsKN, RForest.crossingsKN,
    List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem passFlipped_reads : Record.readoutItems (s.passFlipped fa fW Ra Rw c' K₀ Y) = Record.readoutItems s := by
  unfold Record.readoutItems
  rw [passFlipped_trees, Record.trees_split]
  simp [RTree.readoutsKND, RForest.readoutsKND]

theorem passFlipped_invs : Record.crossingInvs (s.passFlipped fa fW Ra Rw c' K₀ Y) =
    (s.vertexTrees.map Prod.snd).flatMap RTree.crossingsKI ++ (K₀, true) :: s.stretchTrees.flatMap RTree.crossingsKI := by
  unfold Record.crossingInvs
  rw [passFlipped_trees]
  simp [RTree.crossingsKI, RForest.crossingsKI]

theorem lookup_mid {β : Type} {κ K₀ : ℕ} (A B : List (ℕ × β)) (v : β) (hK : K₀ ∉ A.map Prod.fst) :
    (A ++ (K₀, v) :: B).lookup κ = if κ = K₀ then some v else (A ++ B).lookup κ := by
  induction A with
  | nil =>
    by_cases h : κ = K₀
    · subst h; simp [List.lookup]
    · have h1 : (κ == K₀) = false := by simpa using h
      simp [List.lookup, h1, h]
  | cons a A ih =>
    obtain ⟨j, c⟩ := a
    simp only [List.map_cons, List.mem_cons, not_or] at hK
    have ih' := ih hK.2
    by_cases hj : κ = j
    · subst hj
      have hne : κ ≠ K₀ := fun e => hK.1 e.symm
      simp [List.lookup, hne]
    · have h1 : (κ == j) = false := by simpa using hj
      simp only [List.cons_append, List.lookup, h1]
      exact ih'


/-! ## The readings of the pass -/

theorem flipItem_of_key_ne {K₀ : ℕ} {it : RItem} (h : it.key ≠ K₀) : flipItem [K₀] it = it := by
  unfold flipItem; simp [h]

theorem faceReading_one (ds : List ℕ) (R : List RItem) (c : ℕ) : Record.faceReading (ds, [R], c) = R := by
  simp [Record.faceReading]

theorem faceReading_flipMap (f : List ℕ × List (List RItem) × ℕ) (K₀ : ℕ) :
    Record.faceReading (f.1, f.2.1.map (List.map (flipItem [K₀])), f.2.2) = (Record.faceReading f).map (flipItem [K₀]) := by
  simp [Record.faceReading, List.map_flatten, List.map_reverse]

/-- The face `f` of `Record.passFlipped`. -/
theorem passFlipped_getD (hne : fa ≠ fW) (hfa : fa < s.faces.length) (hfW : fW < s.faces.length) (f : ℕ) :
    (s.passFlipped fa fW Ra Rw c' K₀ Y).faces.getD f ([], [], 0) =
      if f = fW then ((s.faces.getD fW ([], [], 0)).1, [Rw.map (flipItem [K₀])], (s.faces.getD fW ([], [], 0)).2.2)
      else if f = fa then ((s.faces.getD fa ([], [], 0)).1, [Ra.map (flipItem [K₀])], c')
      else ((s.faces.getD f ([], [], 0)).1, (s.faces.getD f ([], [], 0)).2.1.map (List.map (flipItem [K₀])),
        (s.faces.getD f ([], [], 0)).2.2) := by
  simp only [Record.passFlipped, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h1 : f = fW
  · subst h1
    rw [List.getElem?_set_self (by simpa using hfW)]
    simp
  · rw [List.getElem?_set_ne (Ne.symm h1)]
    by_cases h2 : f = fa
    · subst h2
      rw [List.getElem?_set_self hfa]
      simp [h1]
    · rw [List.getElem?_set_ne (Ne.symm h2)]
      simp only [h1, h2, ite_false]
      cases s.faces[f]? <;> rfl

/-- **The readings and contents of the record after a pass by a new crossing**: the face `fa` of `k` reads `Ra` and the
face `fW` of `a`, `b` reads `Rw`, the sides of the new crossing exchanged; the other faces keep their readings; `fa`
holds the content `c'`, the other faces keep theirs; the items before the pass are away from the new key, and the
items of `Ra`, `Rw` are items before the pass or sides of the new crossing. -/
structure Record.PassReadings (r : Record) (k fa fW : ℕ) (Ra Rw : List RItem) (c' : ℕ) : Prop where
  hfa : fa < r.faces.length
  hfW : fW < r.faces.length
  hne : fa ≠ fW
  readA : Record.faceReading ((r.passRec k).faces.getD fa ([], [], 0)) = Ra.map (flipItem [r.passKey k])
  readW : Record.faceReading ((r.passRec k).faces.getD fW ([], [], 0)) = Rw.map (flipItem [r.passKey k])
  readO : ∀ f, f ≠ fa → f ≠ fW → Record.faceReading ((r.passRec k).faces.getD f ([], [], 0)) =
    Record.faceReading (r.faces.getD f ([], [], 0))
  contA : Record.faceContent (r.passRec k) fa = c'
  contO : ∀ f, f ≠ fa → Record.faceContent (r.passRec k) f = Record.faceContent r f
  itemsR : ∀ it ∈ r.allItems, it.key ≠ r.passKey k
  itemsRW : ∀ it ∈ Ra ++ Rw, it ∈ r.allItems ∨ (it.key = r.passKey k ∧ it.node = r.passNode k)

variable {letters : List ℕ} {r : Record} {k : ℕ}

theorem faceReading_mem_allItems {t : Record} {f : ℕ} {it : RItem}
    (h : it ∈ Record.faceReading (t.faces.getD f ([], [], 0))) : it ∈ t.allItems := by
  by_cases hf : f < t.faces.length
  · rw [List.getD_eq_getElem _ _ hf] at h
    unfold Record.faceReading at h
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, (List.reverse_perm _).flatten.subset h⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h
    simp [Record.faceReading] at h


/-- The contents of `Record.passFlipped` are those after the pass. -/
theorem passFlipped_faceContent {fa fW : ℕ} {Ra Rw : List RItem} {c' : ℕ} (H : r.PassReadings k fa fW Ra Rw c')
    (f : ℕ) : Record.faceContent ((r.passGrown k).passFlipped fa fW Ra Rw c' (r.passKey k) (r.passNode k)) f =
      Record.faceContent (r.passRec k) f := by
  unfold Record.faceContent
  rw [passFlipped_getD (s := r.passGrown k) H.hne H.hfa H.hfW f]
  by_cases h1 : f = fW
  · subst h1; rw [if_pos rfl]
    have := H.contO f (Ne.symm H.hne)
    unfold Record.faceContent at this
    rw [this]; rfl
  · rw [if_neg h1]
    by_cases h2 : f = fa
    · subst h2; rw [if_pos rfl]
      have := H.contA
      unfold Record.faceContent at this
      rw [this]
    · rw [if_neg h2]
      have := H.contO f h2
      unfold Record.faceContent at this
      rw [this]; rfl

/-- **The record after a pass by a new crossing has the diagram of the placed cup with its sides exchanged.** -/
theorem passFlipped_sameDiagramM (hS : StageInv K letters r) (hs : PassSpot r k)
    (hSP : StageInv K letters (r.passRec k)) (hf : r.passFresh k = true) {fa fW : ℕ} {Ra Rw : List RItem} {c' : ℕ}
    (H : r.PassReadings k fa fW Ra Rw c') :
    Record.SameDiagramM Cat K ((r.passGrown k).passFlipped fa fW Ra Rw c' (r.passKey k) (r.passNode k)) (r.passRec k) := by
  set K₀ := r.passKey k with hK₀
  set Y := r.passNode k with hY
  set r3 := (r.passGrown k).passFlipped fa fW Ra Rw c' K₀ Y with hr3
  have hfz := hs.fz_ne
  have hlenP : (r.passRec k).faces.length = r.faces.length := by rw [passRec_faces hfz, List.length_map]
  have hlen3 : r3.faces.length = r.faces.length := by
    simp [hr3, Record.passFlipped, Record.passGrown]
  have hget := passFlipped_getD (s := r.passGrown k) (Ra := Ra) (Rw := Rw) (c' := c') (K₀ := K₀) (Y := Y)
    H.hne H.hfa H.hfW
  have hflipR : ∀ f, (Record.faceReading (r.faces.getD f ([], [], 0))).map (flipItem [K₀]) =
      Record.faceReading (r.faces.getD f ([], [], 0)) := by
    intro f
    conv_rhs => rw [← List.map_id (Record.faceReading (r.faces.getD f ([], [], 0)))]
    exact List.map_congr_left fun it hit => flipItem_of_key_ne (H.itemsR it (faceReading_mem_allItems hit))
  have hread : ∀ f, Record.faceReading (r3.faces.getD f ([], [], 0)) =
      Record.faceReading ((r.passRec k).faces.getD f ([], [], 0)) := by
    intro f
    rw [hget f]
    by_cases h1 : f = fW
    · subst h1; rw [if_pos rfl, faceReading_one, H.readW]
    · rw [if_neg h1]
      by_cases h2 : f = fa
      · subst h2; rw [if_pos rfl, faceReading_one, H.readA]
      · rw [if_neg h2, faceReading_flipMap, H.readO f h2 h1]
        exact hflipR f
  have hcont : ∀ f, Record.faceContent r3 f = Record.faceContent (r.passRec k) f := by
    intro f
    unfold Record.faceContent
    rw [hget f]
    by_cases h1 : f = fW
    · subst h1; rw [if_pos rfl]
      have := H.contO f (Ne.symm H.hne)
      unfold Record.faceContent at this
      rw [this]; rfl
    · rw [if_neg h1]
      by_cases h2 : f = fa
      · subst h2; rw [if_pos rfl]
        have := H.contA
        unfold Record.faceContent at this
        rw [this]
      · rw [if_neg h2]
        have := H.contO f h2
        unfold Record.faceContent at this
        rw [this]; rfl
  have hcrossR : ∀ x, x ∈ Record.crossingItems (r.passGrown k) ↔ x ∈ Record.crossingItems r := fun x => Iff.rfl
  have hnodP : ((Record.crossingInvs (r.passRec k)).map Prod.fst).Nodup := crossingInvs_keys_nodup hSP.keysNodup
  have hperm : (Record.crossingInvs (r.passRec k)).Perm (Record.crossingInvs r3) := by
    rw [hr3, passFlipped_invs]
    exact passRec_invs_perm hS hs hf
  have hnod3 : ((Record.crossingInvs r3).map Prod.fst).Nodup := (hperm.map Prod.fst).nodup_iff.mp hnodP
  refine
    { program := rfl
      len := by rw [hlenP, hlen3]
      tag := fun f => by rw [nodeTagged_congr (Cat := Cat) (K := K) (r := r3) (r' := r.passRec k) rfl rfl, hcont]
      slots := fun f => by unfold Record.readingSlots; rw [← hread f]; rfl
      crossings := fun κ p => by
        rw [passRec_cross_fresh hS hs hf, hr3, passFlipped_cross, hcrossR]
        tauto
      readouts := fun κ p d => by rw [passRec_reads_fresh hS hs hf, hr3, passFlipped_reads]; rfl
      sideDualEq := by
        funext κ c
        unfold Record.sideDual
        rw [lookup_eq_of_mem_iff_keys hnodP hnod3 (fun b => hperm.mem_iff)]
      leaf := fun _ _ _ _ => rfl
      starts := fun _ _ _ _ => rfl
      aux := fun _ _ _ _ => rfl
      shared := fun q hq => ?_ }
  obtain ⟨h1, h2⟩ := hq
  refine ⟨h1, fun P hP => h2 P ?_⟩
  -- the nodes of the items of the exchanged record are nodes of items after the pass
  have hallP : ∀ it ∈ r.allItems, it ∈ (r.passRec k).allItems := by
    intro it hit
    refine (passRec_allItems_perm hS hs).mem_iff.mpr (List.mem_append_left _ ?_)
    rw [← passRel_of_key_ne (κ := K₀) (p' := Y) (H.itemsR it hit)]
    exact List.mem_map_of_mem hit
  have hYP : Y ∈ Record.itemNodes (r.passRec k) := by
    unfold Record.itemNodes
    simp only [List.mem_append, List.mem_map]
    exact .inl (.inr ⟨(K₀, Y), (passRec_cross_fresh hS hs hf _).mpr (.inr rfl), rfl⟩)
  unfold Record.itemNodes at hP ⊢
  simp only [List.mem_append, List.mem_map] at hP ⊢
  rcases hP with (⟨it, hit, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
  · -- an item of a reading
    obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
    simp only [hr3, Record.passFlipped, List.mem_map] at hg
    obtain ⟨g₀, hg₀, rfl⟩ := hg
    simp only [List.map_flatten.symm, List.mem_map] at hitg
    obtain ⟨it₀, hit₀, rfl⟩ : ∃ it₀ ∈ g₀.2.1.flatten, flipItem [K₀] it₀ = it := by
      exact hitg
    have hnode : (flipItem [K₀] it₀).node = it₀.node := flipItem_node _ _
    rcases List.mem_or_eq_of_mem_set hg₀ with hg₁ | rfl
    · rcases List.mem_or_eq_of_mem_set hg₁ with hg₂ | rfl
      · exact .inl (.inl ⟨it₀, hallP it₀ (List.mem_flatMap.mpr ⟨g₀, hg₂, hit₀⟩), hnode.symm⟩)
      · have hit₁ : it₀ ∈ Ra := by simpa using hit₀
        rcases H.itemsRW it₀ (List.mem_append_left _ hit₁) with hm | ⟨-, hn⟩
        · exact .inl (.inl ⟨it₀, hallP it₀ hm, hnode.symm⟩)
        · rw [hnode, hn]
          unfold Record.itemNodes at hYP
          simpa only [List.mem_append, List.mem_map] using hYP
    · have hit₁ : it₀ ∈ Rw := by simpa using hit₀
      rcases H.itemsRW it₀ (List.mem_append_right _ hit₁) with hm | ⟨-, hn⟩
      · exact .inl (.inl ⟨it₀, hallP it₀ hm, hnode.symm⟩)
      · rw [hnode, hn]
        unfold Record.itemNodes at hYP
        simpa only [List.mem_append, List.mem_map] using hYP
  · rcases (passFlipped_cross x).mp hx with rfl | hx'
    · exact .inl (.inr ⟨(K₀, Y), (passRec_cross_fresh hS hs hf _).mpr (.inr rfl), rfl⟩)
    · exact .inl (.inr ⟨x, (passRec_cross_fresh hS hs hf _).mpr (.inl hx'), rfl⟩)
  · rw [passFlipped_reads] at hx
    exact .inr ⟨x, (passRec_reads_fresh hS hs hf _).mpr hx, rfl⟩

end Pass

end SymPlGH.Paper.Section14Record
