module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeKept
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeRoots

/-!
# The shared leaves after the merge (proof of Lemma 14.23)

A leaf of the program is shared after the merge exactly when it is shared before it (`Record.sbPost_shared`). Every
node that the record after the merge uses, the record before the juxtaposition uses too, and the nodes that only the
latter uses are those of the removed crossings: their crossings and the two sides of each in the merged reading
(`Record.sbPost_roots`). The expressions, which the two records share, reach these (`Record.sbPreMerge_stub_roots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace Record

variable {r : Record} {d : ℕ} (ops : KitFormOps K Kt letters bank Gen) (hI : RunInv K r) (h : SBShape r d)
  (hFS : SBFaceShape r d) (hlen : (r.sbRrE d ops).faces.length = r.faces.length)
  (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
    CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
      (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
include hI h

theorem sb_stub_pre : ∀ e ∈ NormStep.stubs (r.sbParts d).steps, e ∈ (r.sbPreTrees d).flatMap RTree.crossT := by
  intro e he
  rw [sb_stubs_dead] at he
  rcases List.mem_append.mp he with he | he
  · exact sb_mem_pre (sbTx_mem_pre h) (RTree.deadCross_crossT _ e he)
  · exact sb_mem_pre (sbTy_mem_pre h) (RTree.deadCross_crossT _ e he)

omit hI h in
theorem mem_faceReading_allItems {s : Record} {f : ℕ} (hf : f < s.faces.length) {it : RItem}
    (hit : it ∈ Record.faceReading (s.faces.getD f ([], [], 0))) : it ∈ s.allItems := by
  rw [List.getD_eq_getElem _ _ hf] at hit
  unfold Record.faceReading at hit
  obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hit
  exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hf, List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl, hil⟩⟩

omit hI h in
theorem allItems_face {s : Record} {it : RItem} (hit : it ∈ s.allItems) :
    ∃ f < s.faces.length, it ∈ Record.faceReading (s.faces.getD f ([], [], 0)) := by
  obtain ⟨fc, hfc, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨f, hf, rfl⟩ := List.mem_iff_getElem.mp hfc
  obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hit
  refine ⟨f, hf, ?_⟩
  rw [List.getD_eq_getElem _ _ hf]
  exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mpr hl, hil⟩

include hFS hlen hblk in
/-- **The nodes used after the merge are used before it**, and the nodes used only before it are those of the
removed crossings. -/
theorem sbPost_roots (hfs : r.FormsSound K Kt) :
    (∀ p ∈ Record.roots (r.sbPostMerge d ops), p ∈ Record.roots (r.sbPreMerge d ops)) ∧
    (∀ p ∈ Record.roots (r.sbPreMerge d ops), p ∈ Record.roots (r.sbPostMerge d ops) ∨
      ∃ e ∈ NormStep.stubs (r.sbParts d).steps, p = e.2.1) := by
  have hX := sbPreMerge_faces_length ops hlen
  have hpe : (r.sbPostMerge d ops).exprs = (r.sbPreMerge d ops).exprs := rfl
  obtain ⟨c₂, c₁, rd₂, rd₁⟩ := Record.sbPreMerge_content r d ops hFS.i₁_lt hFS.i₂_lt hFS.ne hlen
  have hrot := Record.sbMergedRot_eq hI d h hFS
  have hi₁ : r.sbI₁ d < (r.sbPreMerge d ops).faces.length := by rw [hX]; exact hFS.i₁_lt
  have hi₂ : r.sbI₂ d < (r.sbPreMerge d ops).faces.length := by rw [hX]; exact hFS.i₂_lt
  -- the merged reading is read in the two faces across the bigon
  have merged : ∀ x ∈ r.sbMergedRot d, x ∈ (r.sbPreMerge d ops).allItems := by
    intro x hx
    unfold sbMergedRot at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact mem_faceReading_allItems hi₂ (by rw [rd₂, sbRead₂_split]; exact List.mem_append_right _ hx)
    · exact mem_faceReading_allItems hi₁ (by rw [rd₁]; exact hx)
    · exact mem_faceReading_allItems hi₂ (by rw [rd₂, sbRead₂_split]; exact List.mem_append_left _ hx)
  have tri : ∀ c, c ∈ (r.sbPreTrees d).flatMap RTree.crossT ↔ c ∈ (r.sbPreMerge d ops).trees.flatMap RTree.crossT :=
    fun c => (sbPre_cross_iff hI h c).trans (sbPreMerge_cross_iff hI h ops c).symm
  have rdsame : ∀ x, x ∈ Record.readoutItems (r.sbPostMerge d ops) ↔ x ∈ Record.readoutItems (r.sbPreMerge d ops) := by
    intro x
    unfold sbPostMerge
    rw [Record.withState_reads, sbPreMerge_reads_iff hI h ops]
    exact sbPre_reads_iff hI h x
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · unfold Record.roots at hp ⊢
    rw [List.mem_append] at hp ⊢
    rcases hp with hp | hp
    · left
      rcases mem_itemNodes.mp hp with hp | ⟨κ, hp⟩ | ⟨κ, d', hp⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
        obtain ⟨g, hg, hitg⟩ := allItems_face hit
        refine mem_itemNodes.mpr (.inl ?_)
        by_cases hgm : g = r.sbMF d
        · subst hgm
          have e : (r.sbPostMerge d ops).faces.getD (r.sbMF d) ([], [], 0) = r.sbPostFace d ops := sbPostFaces_mF r d ops
          rw [e] at hitg
          simp only [sbPostFace, Record.faceReading, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.flatten_cons, List.flatten_nil, List.append_nil] at hitg
          rw [stubsFilter_eq] at hitg
          exact List.mem_map.mpr ⟨it, merged it (List.mem_of_mem_filter hitg), rfl⟩
        · obtain ⟨j, hj, e, ep⟩ := sbPost_other r d ops (by rw [← sbPostMerge_faces]; exact hg) hgm
          obtain ⟨h1, h2, h3⟩ := (sbOtherIdx_mem r d).mp (List.getElem_mem hj)
          rw [show (r.sbPostMerge d ops).faces.getD g ([], [], 0) = (r.sbPostMergeFaces d ops).getD g ([], [], 0) from rfl,
            e] at hitg
          unfold Record.faceReading at hitg
          obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hitg
          obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
          obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hil
          have hall : it₀ ∈ r.allItems := by
            rw [List.getD_eq_getElem _ _ h1] at hl₀
            exact List.mem_flatMap.mpr ⟨_, List.getElem_mem h1, List.mem_flatten.mpr ⟨l₀, hl₀, hit₀⟩⟩
          rw [← Record.sbRr_relabel hI h hall]
          refine List.mem_map.mpr ⟨relabel r.sbKeyBound (r.sbRrKeys d) it₀, mem_faceReading_allItems
            (f := (r.sbOtherIdx d)[j]) (by rw [hX]; exact h1) ?_, rfl⟩
          rw [sbPreMerge_face_away ops h1 h2 h3]
          unfold Record.faceReading
          exact List.mem_flatten.mpr ⟨_, List.mem_reverse.mpr (List.mem_map_of_mem hl₀), List.mem_map_of_mem hit₀⟩
      · refine mem_itemNodes.mpr (.inr (.inl ⟨κ, ?_⟩))
        unfold sbPostMerge at hp
        rw [Record.withState_cross] at hp
        obtain ⟨c, hc, ec⟩ := List.mem_map.mp hp
        simp only [Prod.mk.injEq] at ec
        have hc' : c ∈ (r.sbPreTrees d).flatMap RTree.crossT := by
          unfold NState.dropKeys treesState at hc; exact (List.mem_filter.mp hc).1
        rw [mem_crossingItems_iff_sb]
        exact ⟨c.2.2, by rw [← ec.1, ← ec.2]; exact (tri c).mp hc'⟩
      · exact mem_itemNodes.mpr (.inr (.inr ⟨κ, d', (rdsame _).mp hp⟩))
    · right; rw [hpe] at hp; exact hp
  · unfold Record.roots at hp ⊢
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · rcases mem_itemNodes.mp hp with hp | ⟨κ, hp⟩ | ⟨κ, d', hp⟩
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
        obtain ⟨f, hf, hitf⟩ := allItems_face hit
        by_cases hfa : f = r.sbI₂ d ∨ f = r.sbI₁ d
        · have hin : it ∈ r.sbMergedRot d := by
            unfold sbMergedRot
            rcases hfa with rfl | rfl
            · rw [rd₂, sbRead₂_split] at hitf
              rcases List.mem_append.mp hitf with h' | h'
              · exact List.mem_append_right _ h'
              · exact List.mem_append_left _ (List.mem_append_left _ h')
            · rw [rd₁] at hitf; exact List.mem_append_left _ (List.mem_append_right _ hitf)
          by_cases hk : it.key ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst
          · right
            obtain ⟨e, he, ek⟩ := List.mem_map.mp hk
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
            obtain ⟨A, B, C, hR, hk', -⟩ := hblk i hi
            rw [hrot, hR] at hin
            simp only [List.mem_append, List.mem_cons] at hin
            refine ⟨_, he, ?_⟩
            rcases hin with hin | rfl | hin | rfl | hin
            · exact absurd ek.symm (hk' it (by simp [hin]))
            · rfl
            · exact absurd ek.symm (hk' it (by simp [hin]))
            · rfl
            · exact absurd ek.symm (hk' it (by simp [hin]))
          · left
            refine List.mem_append_left _ (mem_itemNodes.mpr (.inl (List.mem_map.mpr ⟨it, ?_, rfl⟩)))
            refine mem_faceReading_allItems (f := r.sbMF d) (sbMF_lt r d ops) ?_
            rw [show (r.sbPostMerge d ops).faces.getD (r.sbMF d) ([], [], 0) = r.sbPostFace d ops from
              sbPostFaces_mF r d ops]
            simp only [sbPostFace, Record.faceReading, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.flatten_cons, List.flatten_nil, List.append_nil]
            rw [stubsFilter_eq]
            exact List.mem_filter.mpr ⟨hin, decide_eq_true hk⟩
        · left
          rw [not_or] at hfa
          obtain ⟨g, hg, hφ⟩ := (sbPhi_facts ops hFS hlen).2.2.2.2 f hf hfa.2
          have hgm : g ≠ r.sbMF d := fun e => by
            rw [e, (sbPhi_facts ops hFS hlen).2.1] at hφ; exact hfa.1 hφ.symm
          obtain ⟨j, hj, e, ep⟩ := sbPost_other r d ops (by rw [← sbPostMerge_faces]; exact hg) hgm
          rw [hφ] at ep
          obtain ⟨h1, h2, h3⟩ := (sbOtherIdx_mem r d).mp (List.getElem_mem hj)
          rw [ep, sbPreMerge_face_away ops h1 h2 h3] at hitf
          unfold Record.faceReading at hitf
          obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hitf
          obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
          obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hil
          have hall : it₀ ∈ r.allItems := by
            rw [List.getD_eq_getElem _ _ h1] at hl₀
            exact List.mem_flatMap.mpr ⟨_, List.getElem_mem h1, List.mem_flatten.mpr ⟨l₀, hl₀, hit₀⟩⟩
          refine List.mem_append_left _ (mem_itemNodes.mpr (.inl (List.mem_map.mpr
            ⟨r.sbRR d it₀, mem_faceReading_allItems (f := g) hg ?_, ?_⟩)))
          · rw [show (r.sbPostMerge d ops).faces.getD g ([], [], 0) = (r.sbPostMergeFaces d ops).getD g ([], [], 0) from rfl,
              e]
            unfold Record.faceReading
            exact List.mem_flatten.mpr ⟨_, List.mem_reverse.mpr (List.mem_map_of_mem hl₀), List.mem_map_of_mem hit₀⟩
          · rw [← Record.sbRr_relabel hI h hall]
      · rw [mem_crossingItems_iff_sb] at hp
        obtain ⟨v, hv⟩ := hp
        by_cases hk : κ ∈ (NormStep.stubs (r.sbParts d).steps).map Prod.fst
        · right
          obtain ⟨e, he, ek⟩ := List.mem_map.mp hk
          refine ⟨e, he, ?_⟩
          have := eq_of_mem_of_fst_nodup (sbPre_cross_keys hI h) ((tri _).mpr hv) (sb_stub_pre hI h e he)
            (by rw [ek])
          subst this; rfl
        · left
          refine List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inl ⟨κ, ?_⟩)))
          exact ((sbPost_sideAgree hI h ops κ hk).cross p).mpr ((mem_crossingItems_iff_sb _ κ p).mpr ⟨v, hv⟩)
      · left
        exact List.mem_append_left _ (mem_itemNodes.mpr (.inr (.inr ⟨κ, d', (rdsame _).mpr hp⟩)))
    · left
      exact List.mem_append_right _ (by rw [hpe]; exact hp)

include Cat hFS hlen hblk in
/-- **A leaf is shared after the merge exactly when it is shared before it.** -/
theorem sbPost_shared (hfs : r.FormsSound K Kt) (q : ℕ) :
    Record.SharedLeaf K (r.sbPostMerge d ops) q ↔ Record.SharedLeaf K (r.sbPreMerge d ops) q := by
  obtain ⟨hsub, hback⟩ := sbPost_roots ops hI h hFS hlen hblk hfs
  have hpp : (r.sbPostMerge d ops).program = (r.sbPreMerge d ops).program := rfl
  have hpe : (r.sbPostMerge d ops).exprs = (r.sbPreMerge d ops).exprs := rfl
  refine sharedLeaf_congr_roots (by rw [hpp]) fun _ => ?_
  rw [hpp]
  constructor
  · rintro ⟨p, hp, hr⟩; exact ⟨p, hsub p hp, hr⟩
  · rintro ⟨p, hp, hr⟩
    rcases hback p hp with hp | ⟨e, he, rfl⟩
    · exact ⟨p, hp, hr⟩
    · obtain ⟨p₀, hp₀, hr₀⟩ := sbPreMerge_stub_roots (Cat := Cat) ops hI hfs hFS e he
      refine ⟨p₀, ?_, ProgReach.trans hr₀ hr⟩
      unfold Record.roots
      exact List.mem_append_right _ (by rw [hpe]; exact hp₀)

end Record

end SymPlGH.Paper.Section14Record
