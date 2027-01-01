module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxMergeSides
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsPost
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverPreCover
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeShared
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedFields

/-!
# The runs of the shaded doubled leaf: the faces across the merge after the box (proof of Lemma 14.23)

Away from the final digon, the record after the merge (`Record.slPostMerge`) has the faces of the record before the
move, the merged face in the place of `W`; the record after the box (`Record.slBoxRec`) has them too, with the box
face last. The merged face holds the merged content and reads the merged reading `M' C_r S_h` without the removed
crossings of the hub (`Record.slPostMerge_getD_W`). Every other face holds the same content and reads the same items in
both records: the re-keying of the move is the relabelling of the re-rooting (`Record.slBoxMerge_tag`,
`Record.slBoxMerge_slots`). The fresh keys and the keys of the removed crossings of the hub are read only in `W` and in
the box face (`Record.slBoxMerge_goneFace`), and the crossings and readout leaves after the merge lie on the program of
the content before the closings (`Record.slBoxMerge_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P}

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) {r : Record} (R : Record) {d : ℕ} (N : ℕ)

set_option hygiene false in
local notation "SB" => r.slBoxRec ops scale R d N
set_option hygiene false in
local notation "PS" => r.slBoxPs ops scale R d N
set_option hygiene false in
local notation "PM" => r.slPostMerge d ops scale N
set_option hygiene false in
local notation "WF" => Section14Record.faceOf r (r.graph.L d)

omit R in
theorem slPostMerge_faces_length : (PM).faces.length = r.faces.length := by
  simp [slPostMerge, Record.withState, slPostFaces]

omit R in
theorem slPostMerge_getD_W (hW : WF < r.faces.length) :
    (PM).faces.getD WF ([], [], 0) = renumberFace (ubKeep r.graph d)
      (r.slDarts d, [stubsFilter (r.slStubsH d) (r.slReading₀ d)], (r.slCl ops scale d N).2.1.node) := by
  show (r.slPostFaces d ops scale N).getD WF ([], [], 0) = _
  rw [List.getD_eq_getElem _ _ (by simpa [slPostFaces] using hW)]
  simp [slPostFaces]

omit R in
theorem slPostMerge_getD_O {f : ℕ} (hf : f < r.faces.length) (hfW : f ≠ WF) :
    (PM).faces.getD f ([], [], 0) = renumberFace (ubKeep r.graph d)
      ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).2.1.map (List.map (r.slRR d)),
        (r.faces.getD f ([], [], 0)).2.2) := by
  show (r.slPostFaces d ops scale N).getD f ([], [], 0) = _
  rw [List.getD_eq_getElem _ _ (by simpa [slPostFaces] using hf), List.getD_eq_getElem _ _ hf]
  simp [slPostFaces, hfW]

theorem slBoxRec_getD_other {f : ℕ} (hf : f < r.faces.length) (hfW : f ≠ WF) :
    (SB).faces.getD f ([], [], 0) =
      ((r.faces.getD f ([], [], 0)).1, (r.faces.getD f ([], [], 0)).2.1.map
        (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), (r.faces.getD f ([], [], 0)).2.2) := by
  rw [slBoxRec_getD_O ops scale r R d N hfW hf, slPreBox_getD_O ops r R d hfW]
  show (r.faces.map fun f => (f.1, f.2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), f.2.2)).getD f
    ([], [], 0) = _
  rw [List.getD_eq_getElem _ _ (by simpa using hf), List.getD_eq_getElem _ _ hf, List.getElem_map]

theorem slBoxMerge_tag (hRp : (PM).program = (SB).program) (hRe : (PM).exprs = (SB).exprs) :
    ∀ f < (PM).faces.length, f ≠ WF → Record.nodeTagged Cat K (PM) (Record.faceContent (PM) f) =
      Record.nodeTagged Cat K (SB) (Record.faceContent (SB) f) := by
  intro f hf hfW
  rw [slPostMerge_faces_length] at hf
  rw [nodeTagged_congr (Cat := Cat) (K := K) hRp hRe]
  congr 1
  unfold Record.faceContent
  rw [slPostMerge_getD_O ops scale N hf hfW, slBoxRec_getD_other ops scale R N hf hfW]
  rfl

theorem slBoxMerge_slots {K' : RecordKit} (hI : RunInv K' r) (h : SLShape r d)
    (hRp : (PM).program = (SB).program) :
    ∀ f < (PM).faces.length, f ≠ WF → Record.readingSlots Cat (PM) f = Record.readingSlots Cat (SB) f := by
  intro f hf hfW
  rw [slPostMerge_faces_length] at hf
  rw [readingSlots_eq_itemSlots, readingSlots_eq_itemSlots, slPostMerge_getD_O ops scale N hf hfW,
    slBoxRec_getD_other ops scale R N hf hfW]
  have hall : ∀ l ∈ (r.faces.getD f ([], [], 0)).2.1, ∀ it ∈ l, it ∈ r.allItems := by
    intro l hl it hit
    rw [List.getD_eq_getElem _ _ hf] at hl
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, List.mem_flatten.mpr ⟨l, hl, hit⟩⟩
  have hmap : (r.faces.getD f ([], [], 0)).2.1.map (List.map (r.slRR d)) =
      (r.faces.getD f ([], [], 0)).2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))) := by
    refine List.map_congr_left fun l hl => List.map_congr_left fun it hit => ?_
    exact (Record.slRr_relabel hI h (hall l hl it hit)).symm
  simp only [renumberFace, Record.faceReading]
  rw [hmap]
  exact itemSlots_congr (Cat := Cat) fun it _ => congrFun (itemLen_of_program Cat hRp) _

omit ops scale R N in
/-- **The removed crossings close at their sides in a reading**: both sides of each are items of the reading, and an
item of a removed key is a side of its crossing. -/
theorem sbMergeCloses_items {s : Record} : ∀ (stubs : List (ℕ × ℕ × Bool)) (X : List RItem),
    SbMergeCloses s stubs X →
      (∀ e ∈ stubs, (⟨e.1, some false, e.2.1⟩ : RItem) ∈ X ∧ (⟨e.1, some true, e.2.1⟩ : RItem) ∈ X) ∧
      ∀ it ∈ X, it.key ∈ stubs.map Prod.fst → ∃ e ∈ stubs, it.key = e.1 ∧ it.node = e.2.1
  | [], _, _ => ⟨fun e he => absurd he List.not_mem_nil, fun it _ hk => absurd hk (by simp)⟩
  | (key, p, inv) :: rest, X, hc => by
    obtain ⟨Nn, C, hX, hN, hC, -, hrest⟩ := hc
    obtain ⟨ih₁, ih₂⟩ := sbMergeCloses_items rest (Nn ++ C) hrest
    have sub : ∀ it, it ∈ Nn ++ C → it ∈ X := fun it hit => by
      rw [hX]; rcases List.mem_append.mp hit with h' | h'
      · exact List.mem_append_left _ h'
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
    refine ⟨fun e he => ?_, fun it hit hk => ?_⟩
    · rcases List.mem_cons.mp he with rfl | he
      · rw [hX]; simp
      · exact ⟨sub _ (ih₁ e he).1, sub _ (ih₁ e he).2⟩
    · rw [hX] at hit
      rcases List.mem_append.mp hit with h' | h'
      · have hne := hN it h'
        have hk' : it.key ∈ rest.map Prod.fst := by
          simp only [List.map_cons, List.mem_cons] at hk; exact hk.resolve_left hne
        obtain ⟨e, he, h1, h2⟩ := ih₂ it (List.mem_append_left _ h') hk'
        exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
      · rcases List.mem_cons.mp h' with rfl | h'
        · exact ⟨(key, p, inv), List.mem_cons_self, rfl, rfl⟩
        rcases List.mem_cons.mp h' with rfl | h'
        · exact ⟨(key, p, inv), List.mem_cons_self, rfl, rfl⟩
        · have hne := hC it h'
          have hk' : it.key ∈ rest.map Prod.fst := by
            simp only [List.map_cons, List.mem_cons] at hk; exact hk.resolve_left hne
          obtain ⟨e, he, h1, h2⟩ := ih₂ it (List.mem_append_right _ h') hk'
          exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩

variable (hI : RunInv K r) (h : SLShape r d)
  (hU : ubKeep r.graph d (r.graph.sbE₁ d) = false ∧ ubKeep r.graph d (r.graph.sbE₂ d) = false)
  (hfin : r.graph.slFinal d = false)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))

include hI h hcnt in
/-- **The fresh keys and the keys of the removed crossings of the hub are read only in `W` and in the box face.** -/
theorem slBoxMerge_goneFace (hW : WF < r.faces.length)
    (hkP : ((r.slPreBox ops R d).allItems.map RItem.vacPair).Nodup)
    (hcl : SbMergeCloses (SB) (r.slStubsH d) (r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d)) :
    ∀ f < (SB).faces.length, ∀ j κ c k : ℕ, (κ ∈ (PS).map Prod.fst ∨ κ ∈ (r.slStubsH d).map Prod.fst) →
      (Record.readingSlots Cat (SB) f)[j]? = some (κ, c, k) → f = WF ∨ f = r.faces.length := by
  intro f hf j κ c k hκ hs
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hfW, hfD⟩ := hne
  rw [slBoxRec_faces_length] at hf
  have hfr : f < r.faces.length := by omega
  rw [readingSlots_eq_itemSlots] at hs
  obtain ⟨it, hit, hkey, -⟩ := mem_itemSlots_sb (Cat := Cat) _ hs
  have hitSB : it ∈ Record.faceReading ((SB).faces.getD f ([], [], 0)) := hit
  rw [slBoxRec_getD_other ops scale R N hfr hfW] at hit
  unfold Record.faceReading at hit
  obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hit
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
  obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hil
  have hall : it₀ ∈ r.allItems := by
    rw [List.getD_eq_getElem _ _ hfr] at hl₀
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hfr, List.mem_flatten.mpr ⟨l₀, hl₀, hit₀⟩⟩
  rcases hκ with hκ | hκ
  · -- a fresh key is above every key of the record before the box
    have hge := slBoxPs_key_ge ops scale r R d N hκ
    have hpre : relabel r.sbKeyBound (r.sbRrKeys d) it₀ ∈ (r.slPreBox ops R d).allItems := by
      have e := slBoxRec_getD_O ops scale r R d N hfW hfr
      have hm : relabel r.sbKeyBound (r.sbRrKeys d) it₀ ∈
          Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)) := by rw [← e]; exact hitSB
      exact mem_faceReading_allItems (by rw [slPreBox_faces_length]; exact hfr) hm
    have hlt := slPreBox_item_lt ops r R d hpre
    omega
  · cases hsd : (relabel r.sbKeyBound (r.sbRrKeys d) it₀).side with
    | none =>
      have h₀ := relabel_side_none_of hsd
      have hoff := sl_readout_off hI h hall h₀
      have hk₀ : (relabel r.sbKeyBound (r.sbRrKeys d) it₀).key = it₀.key := by
        unfold relabel; simp only [Record.sbRrKeys_iff, hoff, ite_false]
      have hrk := (hI.keyed.2 it₀ hall).2 h₀
      unfold Record.readoutKeys at hrk
      obtain ⟨t, ht, hkt⟩ := List.mem_flatMap.mp hrk
      rw [← RTree.readoutKeys_map] at hkt
      obtain ⟨z, hz, ez⟩ := List.mem_map.mp hkt
      have hzP := sl_reads_pre h hcnt z (List.mem_flatMap.mpr ⟨t, ht, hz⟩)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hκ
      have heP := (slPostTrees_sublist h).flatMap RTree.crossT |>.subset (slStubsH_post hI h he)
      refine trees_cross_read_disjoint (slPre_keys hI h hcnt).1 (List.mem_map.mpr ⟨e, heP, rfl⟩)
        (List.mem_map.mpr ⟨z, hzP, ?_⟩)
      rw [ez, ← hk₀, hkey]
    | some b =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hκ
      have hboth := ((sbMergeCloses_items _ _ hcl).1 e he)
      have hxX : (⟨e.1, some b, e.2.1⟩ : RItem) ∈ r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d := by
        cases b
        exacts [hboth.1, hboth.2]
      set x : RItem := ⟨e.1, some b, e.2.1⟩ with hx
      have hxv : x.vacPair = (relabel r.sbKeyBound (r.sbRrKeys d) it₀).vacPair := by
        unfold RItem.vacPair; rw [hkey, hsd]
      have hin : x ∈ Record.faceReading ((r.slPreBox ops R d).faces.getD WF ([], [], 0)) := by
        rw [slPreBox_reading_W ops r R d hW]
        obtain ⟨l, hp, hs⟩ := slBox_rest_subperm r d
        refine hs.subset (hp.mem_iff.mpr ?_)
        simp only [List.mem_append] at hxX ⊢
        rcases hxX with (h' | h') | h'
        · exact .inl (.inr h')
        · exact .inr h'
        · exact .inl (.inl h')
      have e := slBoxRec_getD_O ops scale r R d N hfW hfr
      have hitProgram : relabel r.sbKeyBound (r.sbRrKeys d) it₀ ∈
          Record.faceReading ((r.slPreBox ops R d).faces.getD f ([], [], 0)) := by rw [← e]; exact hitSB
      have hnd := two_faces_nodup hkP (by rw [slPreBox_faces_length]; exact hfr)
        (by rw [slPreBox_faces_length]; exact hW) hfW
      rw [List.map_append] at hnd
      exact List.disjoint_of_nodup_append hnd (List.mem_map_of_mem hitProgram) (by rw [← hxv]; exact List.mem_map_of_mem hin)

omit R in
include hI h in
/-- **The crossings and readout leaves after the merge lie on the program of the content before the closings.** -/
theorem slBoxMerge_nodes : ∀ κ p, ((κ, p) ∈ Record.crossingItems (PM) ∨ ∃ d', (κ, p, d') ∈ Record.readoutItems (PM)) →
    p < (r.slRf₄ ops scale d N).1.program.length := by
  have hb : ∀ t ∈ r.slPostTrees d, t.NodesBelow (r.sbParts d).sLL.2.length := fun t ht =>
    slPre_below hI d t ((slPostTrees_sublist h).subset ht)
  obtain ⟨m₀, h₀⟩ := slProgram_sLL hI d
  obtain ⟨m₂, h₂⟩ := slRf₂_prog_ex ops r d
  obtain ⟨m₃, h₃⟩ := slRetire_prog ops scale (r.graph.slSide d) (r.slLeafTree d) (r.slTu₀ d) N (r.slStubs d)
    (r.slV d) (r.slNX d) (some (r.slCfine d)) (r.slRf₂ ops d)
  obtain ⟨m₄, h₄⟩ := (slRotItems_extends ops ((r.slSegR d).map r.slItemFlag) (r.slRf₃ ops scale d N)).program
  have hlen : (r.sbParts d).sLL.2.length ≤ (r.slRf₄ ops scale d N).1.program.length := by
    show _ ≤ (slRotItems ops ((r.slSegR d).map r.slItemFlag) (r.slRf₃ ops scale d N)).1.program.length
    rw [h₄, show (r.slRf₃ ops scale d N).1.program = _ from h₃, h₂, h₀]
    simp only [List.length_append]; omega
  intro κ p hp
  rcases hp with hp | ⟨d', hp⟩
  · unfold slPostMerge at hp
    rw [Record.withState_cross] at hp
    obtain ⟨c, hc, ec⟩ := List.mem_map.mp hp
    simp only [Prod.mk.injEq] at ec
    obtain ⟨hc, -⟩ := (slPostMerge_crossT c).mp hc
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
    have hkn : (c.1, c.2.1) ∈ t.crossingsKN := by rw [← RTree.crossT_kn]; exact List.mem_map_of_mem hct
    have := (RTree.mem_ritems t (hb t ht) _ ((RTree.near_mem_ritems_iff t _ _).mpr hkn)).2
    rw [← ec.2]; simp only at this; omega
  · unfold slPostMerge at hp
    rw [Record.withState_reads] at hp
    have hr : (κ, p, d') ∈ (r.slPostTrees d).flatMap RTree.readoutsKND := hp
    obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hr
    have := (RTree.mem_ritems t (hb t ht) _ ((RTree.readout_mem_ritems t κ p).mpr ⟨d', hxt⟩)).2
    simp only at this; omega

include hI h in
/-- An other face reads the same items after the merge as after the box. -/
theorem slBoxMerge_reading_O {f : ℕ} (hf : f < r.faces.length) (hfW : f ≠ WF) :
    Record.faceReading ((PM).faces.getD f ([], [], 0)) = Record.faceReading ((SB).faces.getD f ([], [], 0)) := by
  rw [slPostMerge_getD_O ops scale N hf hfW, slBoxRec_getD_other ops scale R N hf hfW]
  have hall : ∀ l ∈ (r.faces.getD f ([], [], 0)).2.1, ∀ it ∈ l, it ∈ r.allItems := by
    intro l hl it hit
    rw [List.getD_eq_getElem _ _ hf] at hl
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, List.mem_flatten.mpr ⟨l, hl, hit⟩⟩
  have hmap : (r.faces.getD f ([], [], 0)).2.1.map (List.map (r.slRR d)) =
      (r.faces.getD f ([], [], 0)).2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))) := by
    refine List.map_congr_left fun l hl => List.map_congr_left fun it hit => ?_
    exact (Record.slRr_relabel hI h (hall l hl it hit)).symm
  simp only [renumberFace, Record.faceReading]
  rw [hmap]

include hI h hU hfin hcnt in
/-- **A leaf is shared after the merge exactly when it is shared after the box**: the nodes that the record after the
merge uses are used after the box, and the nodes used only after the box, those of the fresh crossings and of the
removed crossings of the hub, are reached from the expressions. -/
theorem slBoxMerge_shared (hFS : SLFaceShape r d)
    (hfresh : ∀ κ ∈ (PS).map Prod.fst, κ ∉ ((r.slBoxTrees₀ d).map Prod.snd ++
      (r.slBoxStretches d).flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys)
    (hRp : (PM).program = (SB).program) (hRe : (PM).exprs = (SB).exprs)
    (hcl : SbMergeCloses (SB) (r.slStubsH d) (r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d))
    (hcu : ∀ κ p p', (κ, p) ∈ Record.crossingItems (SB) → (κ, p') ∈ Record.crossingItems (SB) → p = p')
    (hroots : ∀ x ∈ PS, ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ x.2)
    (hstubR : ∀ e ∈ r.slStubsH d, ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ e.2.1)
    (q : ℕ) : Record.SharedLeaf K (PM) q ↔ Record.SharedLeaf K (SB) q := by
  have hW := hFS.W_lt
  have hread := slBox_reading hI h hFS
  have hlenS : (SB).faces.length = r.faces.length + 1 := slBoxRec_faces_length ops scale r R d N
  have hlenP := slPostMerge_faces_length ops scale N (r := r) (d := d)
  have hWread : Record.faceReading ((PM).faces.getD WF ([], [], 0)) =
      stubsFilter (r.slStubsH d) (r.slReading₀ d) := by
    rw [slPostMerge_getD_W ops scale N hW]; exact faceReading_single _ _ _
  -- the items after the merge are items after the box
  have itemsPS : ∀ it ∈ (PM).allItems, it ∈ (SB).allItems := by
    intro it hit
    obtain ⟨f, hf, hitf⟩ := allItems_face hit
    rw [hlenP] at hf
    by_cases hfW : f = WF
    · rw [hfW, hWread, stubsFilter_eq, ← hread] at hitf
      have hm := (List.mem_filter.mp hitf).1
      have hWl : WF < (SB).faces.length := by rw [hlenS]; omega
      have hDl : r.faces.length < (SB).faces.length := by rw [hlenS]; omega
      simp only [List.mem_append] at hm
      rcases hm with (h' | h') | h'
      · exact mem_faceReading_allItems (s := SB) (f := WF) hWl
          (by rw [slBoxRec_reading_W ops scale r R d N hW]; simp [h'])
      · exact mem_faceReading_allItems (s := SB) (f := r.faces.length) hDl
          (by rw [slBoxRec_reading_box ops scale r R d N]; simp [h'])
      · exact mem_faceReading_allItems (s := SB) (f := WF) hWl
          (by rw [slBoxRec_reading_W ops scale r R d N hW]; simp [h'])
    · rw [slBoxMerge_reading_O ops scale R N hI h hf hfW] at hitf
      exact mem_faceReading_allItems (by rw [hlenS]; omega) hitf
  have crossPS : ∀ κ p, (κ, p) ∈ Record.crossingItems (PM) → (κ, p) ∈ Record.crossingItems (SB) := by
    intro κ p hp
    unfold slPostMerge at hp
    rw [Record.withState_cross] at hp
    obtain ⟨c, hc, ec⟩ := List.mem_map.mp hp
    simp only [Prod.mk.injEq] at ec
    obtain ⟨hc, -⟩ := (slPostMerge_crossT c).mp hc
    have hnf := slPost_cross_notFresh ops scale R N hI h hU hfin hcnt hfresh hc
    have := (slBox_cross_post ops scale R N hI h hU hfin hcnt c hnf).mpr hc
    rw [mem_crossingItems_iff_sb]
    exact ⟨c.2.2, by rw [← ec.1, ← ec.2]; exact this⟩
  have readPS : ∀ κ p d', (κ, p, d') ∈ Record.readoutItems (PM) ↔ (κ, p, d') ∈ Record.readoutItems (SB) := by
    intro κ p d'
    unfold slPostMerge
    rw [Record.withState_reads]
    show (κ, p, d') ∈ (r.slPostTrees d).flatMap RTree.readoutsKND ↔ (κ, p, d') ∈ (SB).trees.flatMap RTree.readoutsKND
    rw [slBoxRec_readsT, slBox_post_reads hI h hU hfin hcnt]
  -- the roots after the merge are roots after the box
  have hsub : ∀ p ∈ Record.roots (PM), p ∈ Record.roots (SB) := by
    intro p hp
    unfold Record.roots at hp ⊢
    rcases List.mem_append.mp hp with hp | hp
    · refine List.mem_append_left _ ?_
      rcases mem_itemNodes.mp hp with h₁ | ⟨κ, h₁⟩ | ⟨κ, d', h₁⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h₁
        exact mem_itemNodes.mpr (.inl (List.mem_map_of_mem (itemsPS it hit)))
      · exact mem_itemNodes.mpr (.inr (.inl ⟨κ, crossPS κ p h₁⟩))
      · exact mem_itemNodes.mpr (.inr (.inr ⟨κ, d', (readPS κ p d').mp h₁⟩))
    · exact List.mem_append_right _ (by rw [← hRe]; exact hp)
  -- every root after the box is a root after the merge or is reached from the expressions
  have hstubItem : ∀ it ∈ r.slBoxM d ++ r.slBoxCr d ++ r.slBoxSg d,
      it.node ∈ Record.roots (PM) ∨ ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ it.node := by
    intro it hit
    by_cases hk : it.key ∈ (r.slStubsH d).map Prod.fst
    · obtain ⟨e, he, -, hn⟩ := (sbMergeCloses_items _ _ hcl).2 it hit hk
      rw [hn]; exact .inr (hstubR e he)
    · left
      unfold Record.roots
      refine List.mem_append_left _ (mem_itemNodes.mpr (.inl (List.mem_map_of_mem ?_)))
      refine mem_faceReading_allItems (by rw [hlenP]; exact hW) ?_
      rw [hWread, stubsFilter_eq, ← hread]
      exact List.mem_filter.mpr ⟨hit, by simpa using hk⟩
  have hback : ∀ p ∈ Record.roots (SB), p ∈ Record.roots (PM) ∨
      ∃ p₀ ∈ (SB).exprs.flatMap ENode.portRoots, ProgReach (SB).program p₀ p := by
    intro p hp
    unfold Record.roots at hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases mem_itemNodes.mp hp with h₁ | ⟨κ, h₁⟩ | ⟨κ, d', h₁⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp h₁
        obtain ⟨f, hf, hitf⟩ := allItems_face hit
        rw [hlenS] at hf
        by_cases hfW : f = WF
        · rw [hfW, slBoxRec_reading_W ops scale r R d N hW] at hitf
          rcases List.mem_append.mp hitf with h' | h'
          · unfold slFarIts at h'
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h'
            exact .inr (hroots x hx)
          · refine hstubItem it ?_
            rcases List.mem_append.mp h' with h'' | h''
            · exact List.mem_append_right _ h''
            · exact List.mem_append_left _ (List.mem_append_left _ h'')
        · by_cases hfD : f = r.faces.length
          · rw [hfD, slBoxRec_reading_box ops scale r R d N] at hitf
            rcases List.mem_append.mp hitf with h' | h'
            · exact hstubItem it (List.mem_append_left _ (List.mem_append_right _ h'))
            · unfold slNearIts at h'
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h')
              exact .inr (hroots x hx)
          · have hfr : f < r.faces.length := by omega
            rw [← slBoxMerge_reading_O ops scale R N hI h hfr hfW] at hitf
            left; unfold Record.roots
            exact List.mem_append_left _ (mem_itemNodes.mpr (.inl (List.mem_map_of_mem
              (mem_faceReading_allItems (by rw [hlenP]; exact hfr) hitf))))
      · obtain ⟨v, hv⟩ := (mem_crossingItems_iff_sb _ _ _).mp h₁
        rcases (slBoxRec_crossT ops scale R N _).mp hv with hT | hF
        · have hpost := (slBox_post_cross hI h hU hfin hcnt _).mp hT
          by_cases hks : κ ∈ r.slHubStubKeys d
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((slStubsH_mem hI h).mpr hks)
            have hep := slStubsH_post hI h he
            have hnf := slPost_cross_notFresh ops scale R N hI h hU hfin hcnt hfresh hep
            have heS := (slBox_cross_post ops scale R N hI h hU hfin hcnt _ hnf).mpr hep
            have hpe := hcu e.1 p e.2.1 h₁ ((mem_crossingItems_iff_sb _ _ _).mpr ⟨e.2.2, heS⟩)
            rw [hpe]; exact .inr (hstubR e he)
          · left; unfold Record.roots
            refine List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inl ⟨κ, ?_⟩)))
            unfold slPostMerge
            rw [Record.withState_cross]
            exact List.mem_map.mpr ⟨(κ, p, v), (slPostMerge_crossT _).mpr ⟨hpost, hks⟩, rfl⟩
        · obtain ⟨x, hx, ex⟩ := List.mem_map.mp hF
          simp only [Prod.mk.injEq] at ex
          rw [← ex.2.1]; exact .inr (hroots x hx)
      · left; unfold Record.roots
        exact List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inr ⟨κ, d', (readPS κ p d').mpr h₁⟩)))
    · left; unfold Record.roots
      exact List.mem_append_right _ (by rw [hRe]; exact hp)
  refine sharedLeaf_congr_roots (by rw [hRp]) fun _ => ?_
  rw [hRp]
  constructor
  · rintro ⟨p, hp, hr⟩; exact ⟨p, hsub p hp, hr⟩
  · rintro ⟨p, hp, hr⟩
    rcases hback p hp with hp' | ⟨p₀, hp₀, hr₀⟩
    · exact ⟨p, hp', hr⟩
    · refine ⟨p₀, ?_, ProgReach.trans hr₀ hr⟩
      unfold Record.roots
      exact List.mem_append_right _ (by rw [hRe]; exact hp₀)

end Record

end SymPlGH.Paper.Section14Record
