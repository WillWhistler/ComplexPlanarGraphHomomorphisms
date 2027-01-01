module

public import SymPlGH.Paper.Section14RecordMoveShadedGhostWords
public import SymPlGH.Paper.Section14RecordMoveShadedInvEntries
public import SymPlGH.Paper.Section14RecordMoveShadedCounts

/-!
# The merged content reads the merged reading (proof of Lemma 14.23, `Boxes`)

The groups of the merged content before the closings (`Record.sbPre`), merged in neighbouring blocks, read the strings
of the items of the merged reading before the normal forms (`Record.sb_pre_coarse`): the old items their old strings,
the grafts at `Q_y` and `P_x` the pieces they stand for.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Lists of entries rotated to end at a dart -/

theorem dropLast_rev_flatten {α : Type} : ∀ (G : List (List α)), 2 ≤ G.length →
    ((G.drop 1).dropLast).reverse.flatten ++ G.headD [] = G.dropLast.reverse.flatten
  | a :: b :: t, _ => by
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    simp

theorem rotate_parts {α : Type} (E : List (List α)) (i : ℕ) (hi : i < E.length) (h2 : 2 ≤ E.length) :
    (((E.rotate (i + 1)).drop 1).dropLast).reverse.flatten ++ (E.rotate (i + 1)).headD [] =
      (E.take i).reverse.flatten ++ (E.drop (i + 1)).reverse.flatten ∧
    (E.rotate (i + 1)).getLastD [] = E.getD i [] := by
  have hr : E.rotate (i + 1) = E.drop (i + 1) ++ (E.take i ++ [E[i]]) := by
    rw [List.rotate_eq_drop_append_take (by omega), List.take_succ, List.getElem?_eq_getElem hi]; rfl
  refine ⟨?_, ?_⟩
  · rw [dropLast_rev_flatten _ (by simp; omega), hr, ← List.append_assoc, List.dropLast_concat]
    simp
  · rw [hr, List.getD_eq_getElem _ _ hi, ← List.append_assoc, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl

/-! ## The keys of the grafts -/

theorem ygR_key : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (fs.filter fun f => !f.1).length ≤ keys.length →
    ∀ it ∈ (ygR fs keys nodes).ritems, it.key ∈ keys ∨ ∃ f ∈ fs, it.key ∈ f.2.keys
  | [], _, _, _, it, h => by simp [ygR, RTree.ritems, RForest.ritems] at h
  | f :: fs, keys, nodes, hlen, it, h => by
    by_cases hf : f.1 = true
    · have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by
        simp [ygR, hf]
      rw [e] at h
      simp only [RTree.ritems, RForest.ritems, List.append_nil, List.mem_append] at h
      rcases h with h | h
      · exact .inr ⟨f, List.mem_cons_self, RTree.key_mem_of_ritems_norm _ it h⟩
      · rcases ygR_key fs keys nodes (by simpa [List.filter_cons, hf] using hlen) it h with h' | ⟨g, hg, h'⟩
        · exact .inl h'
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h'⟩
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨k, ks, rfl⟩ : ∃ k ks, keys = k :: ks := by
        cases keys with
        | nil => simp [List.filter_cons, hf'] at hlen
        | cons k ks => exact ⟨k, ks, rfl⟩
      have hlen' : (fs.filter fun f => !f.1).length ≤ ks.length := by
        simp [List.filter_cons, hf'] at hlen; omega
      have tl : ∀ it ∈ (ygR fs ks nodes.tail).ritems, it.key ∈ k :: ks ∨ ∃ g ∈ f :: fs, it.key ∈ g.2.keys := by
        intro it h
        rcases ygR_key fs ks nodes.tail hlen' it h with h' | ⟨g, hg, h'⟩
        · exact .inl (List.mem_cons_of_mem _ h')
        · exact .inr ⟨g, List.mem_cons_of_mem _ hg, h'⟩
      cases hn : nodes.headD none with
      | none =>
        have e : ygR (f :: fs) (k :: ks) nodes = ygR fs ks nodes.tail := by
          simp only [ygR, hf', Bool.false_eq_true, ite_false]; rw [hn]; rfl
        rw [e] at h; exact tl it h
      | some p =>
        have e : ygR (f :: fs) (k :: ks) nodes = .crossing k p true (ygR fs ks nodes.tail) := by
          simp only [ygR, hf', Bool.false_eq_true, ite_false]; rw [hn]; rfl
        rw [e] at h
        simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        · rw [h]; exact .inl List.mem_cons_self
        · exact tl it h
        · rw [h]; exact .inl List.mem_cons_self

theorem xgR_key (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    ∀ it ∈ (xgR key p fs).ritems, it.key = key ∨ ∃ f ∈ fs, it.key ∈ f.2.keys := by
  intro it h
  have hf : ∀ it ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).ritems,
      ∃ f ∈ fs, it.key ∈ f.2.keys := by
    intro it h
    rw [RForest.ritems_ofListS'] at h
    obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp h
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht
    exact ⟨f, (List.mem_filter.mp hf).1, RTree.key_mem_of_ritems_norm _ it hit⟩
  cases p with
  | none => exact .inr (hf it h)
  | some p =>
    simp only [xgR, RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with h | h | h
    · rw [h]; exact .inl rfl
    · exact .inr (hf it h)
    · rw [h]; exact .inl rfl


namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

theorem mem_stretchTrees_of_lookup' (e : ℕ) :
    ∀ f ∈ (r.stretches.lookup e).getD [], f.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
  intro f hf
  cases h : r.stretches.lookup e with
  | none => simp [h] at hf
  | some l =>
    rw [h] at hf
    exact List.mem_flatMap.mpr ⟨(e, l), mem_of_lookup' h, List.mem_map.mpr ⟨f, hf, rfl⟩⟩

/-- **The items of the grafts are not re-keyed.** -/
theorem sbRR_ghost {it : RItem}
    (h : 2 * r.sbKeyBound ≤ it.key ∨ ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, it.key ∈ f.2.keys) :
    r.sbRR d it = it := by
  obtain ⟨hx, hy⟩ := sb_pathKeys_lt hI d
  have hnd : ((r.vertexTrees.map Prod.snd).flatMap RTree.keys ++
      (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys).Nodup := by
    have := hI.keysNodup; unfold Record.rtrees at this; rwa [List.flatMap_append] at this
  have hvert : ∀ (i : ℕ) κ, κ ∈ (r.vertexTrees.getD i (0, .equality .nil)).2.keys →
      κ ∈ (r.vertexTrees.map Prod.snd).flatMap RTree.keys := by
    intro i κ hκ
    by_cases hi : i < r.vertexTrees.length
    · rw [List.getD_eq_getElem _ _ hi] at hκ
      exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hi), hκ⟩
    · rw [List.getD_eq_default _ _ (by omega)] at hκ
      simp [RTree.keys, RForest.keys] at hκ
  have hout : ∀ (i : ℕ) (keys : List ℕ), (∀ κ ∈ keys, κ ∈ (r.vertexTrees.getD i (0, .equality .nil)).2.keys) →
      (∀ κ ∈ keys, κ < r.sbKeyBound) → it.key ∉ keys := by
    intro i keys hk hb hm
    rcases h with h | ⟨f, hf, hkf⟩
    · have := hb _ hm; omega
    · have hs : it.key ∈ (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys := by
        refine List.mem_flatMap.mpr ⟨f.2, ?_, hkf⟩
        rcases List.mem_append.mp hf with hf | hf
        · exact mem_stretchTrees_of_lookup' hI _ f hf
        · exact mem_stretchTrees_of_lookup' hI _ f hf
      exact (List.nodup_append.mp hnd).2.2 _ (hvert i _ (hk _ hm)) _ hs rfl
  have h₁ := hout (r.sbParts d).iy (r.sbParts d).vy.2 (sbRerootAt_keys_sub _ _ _ _) hy
  have h₂ := hout (r.sbParts d).ix (r.sbParts d).vx.2 (sbRerootAt_keys_sub _ _ _ _) hx
  unfold sbRR
  rw [RItem.reroot_of_not_mem h₁, RItem.reroot_of_not_mem h₂]

end Record


theorem cupWordsO_eq {ws : WordProgram} {o : Option ℕ} {l : List (ℕ × Bool)} (h : o = none → l = []) :
    cupWordsO ws o l = cupWords ws l := by
  cases o with
  | none => rw [h rfl]; rfl
  | some _ => rfl

theorem dualCupWordsO_eq {ws : WordProgram} {o : Option ℕ} {l : List (ℕ × Bool)} (h : o = none → l = []) :
    dualCupWordsO ws o l = dualCupWords ws l := by
  cases o with
  | none => rw [h rfl]; rfl
  | some _ => rfl

theorem stretchContour_append (a b : List (Bool × RTree)) :
    stretchContour (a ++ b) = stretchContour a ++ stretchContour b := by simp [stretchContour]

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

omit d in
/-- The entry of a dart of a face starts with the items of the stretch across its edge. -/
theorem sb_entry_starts {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {i : ℕ} (hi : i ∈ f.1) :
    r.stretchItems (r.graph.right.getD i 0) <+: f.2.1.getD (f.1.idxOf i) [] := by
  have hlen := hI.facesNodup.2.2 f hf
  have hj : f.1.idxOf i < f.1.length := List.idxOf_lt_length_of_mem hi
  have hj' : f.1.idxOf i < f.2.1.length := by rw [hlen]; exact hj
  have hmem : (i, f.2.1.getD (f.1.idxOf i) []) ∈ f.1.zip f.2.1 := by
    rw [List.getD_eq_getElem _ _ hj']
    have hz : f.1.idxOf i < (f.1.zip f.2.1).length := by simp [hlen, hj]
    have := List.getElem_mem hz
    rw [List.getElem_zip] at this
    simpa [List.getElem_idxOf] using this
  exact hI.entriesStart f hf _ hmem

/-- The items of a stretch read the strings of its contour, on the program of the move. -/
theorem stretch_words (e : ℕ) :
    (stretchItemsOf ((r.stretches.lookup e).getD [])).map r.itemWord =
      cupWords (r.sb d).program (stretchContour ((r.stretches.lookup e).getD [])) := by
  have key : ∀ fs : List (Bool × RTree), (∀ f ∈ fs, f.2 ∈ r.rtrees) →
      (stretchItemsOf fs).map r.itemWord = cupWords r.program (stretchContour fs) := by
    intro fs
    induction fs with
    | nil => intro; rfl
    | cons f fs ih =>
      intro h
      simp only [stretchItemsOf, stretchContour, List.flatMap_cons, List.map_append] at ih ⊢
      rw [Record.ritems_itemWord hI.keysNodup (h f List.mem_cons_self), ih fun g hg => h g (List.mem_cons_of_mem _ hg),
        cupWords_append]
  rw [key _ (r.mem_rtrees_of_lookup e)]
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  rw [hmore, cupWords_grow]
  intro x hx
  obtain ⟨f, hf, hx⟩ := List.mem_flatMap.mp hx
  exact RTree.contour_below f.2 (Record.fine_stretch hI e f hf).1 x hx

/-- **The groups of the merged content before the closings, merged in neighbouring blocks, read the strings of the
items of the merged reading before the normal forms.** -/
theorem sb_pre_coarse (hFS : SBFaceShape r d) (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d)
    (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) :
    Coarsens (r.sbPre d) ((r.sbReading₀ d).map (r.sbV d)) := by
  have h₁ : r.sbF₁ d ∈ r.faces := by
    unfold Record.sbF₁; rw [List.getD_eq_getElem _ _ hFS.i₁_lt]; exact List.getElem_mem _
  have h₂ : r.sbF₂ d ∈ r.faces := by
    unfold Record.sbF₂; rw [List.getD_eq_getElem _ _ hFS.i₂_lt]; exact List.getElem_mem _
  set E₁ := (r.sbF₁ d).2.1 with hE₁
  set E₂ := (r.sbF₂ d).2.1 with hE₂
  set i₁ := (r.sbF₁ d).1.idxOf (r.graph.sbQ d) with hi₁
  set i₂ := (r.sbF₂ d).1.idxOf (r.graph.sbP d) with hi₂
  have hl₁ := hI.facesNodup.2.2 _ h₁
  have hl₂ := hI.facesNodup.2.2 _ h₂
  have hlt₁ : i₁ < E₁.length := by rw [hE₁, hl₁]; exact List.idxOf_lt_length_of_mem hFS.q_mem
  have hlt₂ : i₂ < E₂.length := by rw [hE₂, hl₂]; exact List.idxOf_lt_length_of_mem hFS.p_mem
  obtain ⟨P₁, L₁⟩ := rotate_parts E₁ i₁ hlt₁ (by rw [hE₁, hl₁]; exact hFS.len₁)
  obtain ⟨P₂, L₂⟩ := rotate_parts E₂ i₂ hlt₂ (by rw [hE₂, hl₂]; exact hFS.len₂)
  have hG₁ : (r.sbG₁ d).2.1 = E₁.rotate (i₁ + 1) := rfl
  have hG₂ : (r.sbG₂ d).2.1 = E₂.rotate (i₂ + 1) := rfl
  -- the merged reading by its parts
  have e₀ : r.sbReading₀ d =
      (((r.sbG₂ d).2.1.drop 1).dropLast.reverse.flatten ++ (r.sbG₂ d).2.1.headD []).map (r.sbRR d) ++
      ((r.sbParts d).yg.ritems.map (r.sbRR d) ++
      ((((r.sbG₁ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).I).length ++
        (((r.sbG₁ d).2.1.drop 1).dropLast.reverse.flatten ++ (r.sbG₁ d).2.1.headD [])).map (r.sbRR d) ++
      ((r.sbParts d).xg.ritems.map (r.sbRR d) ++
      (((r.sbG₂ d).2.1.getLastD []).drop (stretchItemsOf (r.sbParts d).J).length).map (r.sbRR d)))) := by
    simp [Record.sbReading₀, Record.faceReading, Record.sbE₁', Record.sbE₂', List.map_reverse, List.reverse_append,
      List.flatten_append, List.map_flatten, List.map_append, List.append_assoc]
  rw [hG₁, hG₂, P₁, P₂, L₁, L₂] at e₀
  -- the old items read their old strings
  have hall : ∀ f ∈ r.faces, ∀ x ∈ f.2.1.flatten, x ∈ r.allItems := fun f hf x hx =>
    List.mem_flatMap.mpr ⟨f, hf, hx⟩
  have hsub : ∀ (E : List (List RItem)) (i n : ℕ) x, (x ∈ (E.take i).reverse.flatten ∨ x ∈ (E.drop (i + 1)).reverse.flatten ∨
      x ∈ (E.getD i []).drop n ∨ x ∈ (E.getD i []).take n) → x ∈ E.flatten := by
    intro E i n x hx
    have hj : ∀ y, y ∈ E.getD i [] → y ∈ E.flatten := fun y hy => by
      by_cases hlt : i < E.length
      · rw [List.getD_eq_getElem _ _ hlt] at hy
        exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, hy⟩
      · rw [List.getD_eq_default _ _ (by omega)] at hy; simp at hy
    rcases hx with hx | hx | hx | hx
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_take (List.mem_reverse.mp hl), hx⟩
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hx⟩
    · exact hj x (List.mem_of_mem_drop hx)
    · exact hj x (List.mem_of_mem_take hx)
  have hold : ∀ l : List RItem, (∀ x ∈ l, x ∈ r.allItems) → (l.map (r.sbRR d)).map (r.sbV d) = l.map r.itemWord := by
    intro l hl; rw [List.map_map]; exact List.map_congr_left fun x hx => Record.sbV_rr hI d (hl x hx)
  have oA := hold ((E₂.take i₂).reverse.flatten) fun x hx => hall _ h₂ x (hsub E₂ i₂ 0 x (.inl hx))
  have oB := hold ((E₂.drop (i₂ + 1)).reverse.flatten) fun x hx => hall _ h₂ x (hsub E₂ i₂ 0 x (.inr (.inl hx)))
  have oC := hold ((E₁.getD i₁ []).drop (stretchItemsOf (r.sbParts d).I).length) fun x hx =>
    hall _ h₁ x (hsub E₁ i₁ _ x (.inr (.inr (.inl hx))))
  have oD := hold ((E₁.take i₁).reverse.flatten) fun x hx => hall _ h₁ x (hsub E₁ i₁ 0 x (.inl hx))
  have oE := hold ((E₁.drop (i₁ + 1)).reverse.flatten) fun x hx => hall _ h₁ x (hsub E₁ i₁ 0 x (.inr (.inl hx)))
  have oF := hold ((E₂.getD i₂ []).drop (stretchItemsOf (r.sbParts d).J).length) fun x hx =>
    hall _ h₂ x (hsub E₂ i₂ _ x (.inr (.inr (.inl hx))))
  -- the grafts are not re-keyed
  have hJI : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2 ∈ r.rtrees := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact r.mem_rtrees_of_lookup _ f h
    · exact r.mem_rtrees_of_lookup _ f h
  have hlenL : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
    have h := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
    have h' : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := h
    rw [List.length_map, List.length_range, h']
  have hyg : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 := rfl
  have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  have ryg : (r.sbParts d).yg.ritems.map (r.sbRR d) = (r.sbParts d).yg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).yg.ritems]
    refine List.map_congr_left fun it hit => ?_
    rw [hyg] at hit
    refine Record.sbRR_ghost hI d ?_
    rcases ygR_key _ _ _ hlenL it hit with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h; exact .inl (by rw [← hi]; omega)
    · exact .inr h
  have rxg : (r.sbParts d).xg.ritems.map (r.sbRR d) = (r.sbParts d).xg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).xg.ritems]
    refine List.map_congr_left fun it hit => ?_
    rw [hxg] at hit
    refine Record.sbRR_ghost hI d ?_
    rcases xgR_key _ _ _ it hit with h | h
    · exact .inl (by rw [h])
    · exact .inr h
  rw [e₀]
  simp only [List.map_append, ryg, rxg, oA, oB, oC, oD, oE, oF]
  -- the pieces of the grafts
  have hT₁ : ((E₁.getD i₁ []).take (stretchItemsOf (r.sbParts d).I).length) = stretchItemsOf (r.sbParts d).I := by
    have hp := sb_entry_starts hI h₁ hFS.q_mem
    rw [show r.graph.right.getD (r.graph.sbQ d) 0 = r.graph.sbE₁ d from hR₁] at hp
    exact List.prefix_iff_eq_take.mp hp |>.symm
  have hT₂ : ((E₂.getD i₂ []).take (stretchItemsOf (r.sbParts d).J).length) = stretchItemsOf (r.sbParts d).J := by
    have hp := sb_entry_starts hI h₂ hFS.p_mem
    rw [show r.graph.right.getD (r.graph.sbP d) 0 = r.graph.sbE₂ d from hR₂] at hp
    exact List.prefix_iff_eq_take.mp hp |>.symm
  have wJ := stretch_words hI d (r.graph.sbE₂ d)
  have wI := stretch_words hI d (r.graph.sbE₁ d)
  have cyg := sb_ygR_coarse hI d _ _ _ hJI (sb_leftNodes_ok hI d) (fun k hk => by
    obtain ⟨i, -, hi⟩ := List.mem_map.mp hk; omega) hlenL
  rw [← hyg] at cyg
  have cxg := sb_xg_coarse hI d
  have eI := cupWordsO_eq (ws := (r.sb d).program) (l := r.sbIc d) (sb_sI_none hI d)
  have eI' := dualCupWordsO_eq (ws := (r.sb d).program) (l := r.sbIc d) (sb_sI_none hI d)
  have eL := cupWordsO_eq (ws := (r.sb d).program) (l := r.sbLc d) (sb_sLL_none hI d)
  have eL' := dualCupWordsO_eq (ws := (r.sb d).program) (l := r.sbLc d) (sb_sLL_none hI d)
  unfold Record.sbPre
  rw [eI, eI', eL, eL']
  have hR₂' : r.sbRot₂ d = (E₂.drop (i₂ + 1)).reverse.flatten ++ stretchItemsOf (r.sbParts d).J := by
    rw [← hT₂]; rfl
  have hR₁' : r.sbRot₁ d = (E₁.drop (i₁ + 1)).reverse.flatten ++ stretchItemsOf (r.sbParts d).I := by
    rw [← hT₁]; rfl
  rw [hR₂', hR₁', List.map_append, List.map_append]
  rw [show stretchItemsOf (r.sbParts d).J = stretchItemsOf ((r.stretches.lookup (r.graph.sbE₂ d)).getD []) from rfl, wJ,
    show stretchItemsOf (r.sbParts d).I = stretchItemsOf ((r.stretches.lookup (r.graph.sbE₁ d)).getD []) from rfl, wI]
  rw [stretchContour_append, cupWords_append] at cyg
  have := ((((Coarsens.refl ((r.sbZ₂ d).map r.itemWord ++ ((E₂.drop (i₂ + 1)).reverse.flatten).map r.itemWord)).append
    cyg).append (Coarsens.refl ((r.sbY₁ d).map r.itemWord ++ ((E₁.drop (i₁ + 1)).reverse.flatten).map r.itemWord))).append
    cxg).append (Coarsens.refl ((r.sbRest₂ d).map r.itemWord))
  refine this.of_eq ?_ ?_
  · simp only [List.append_assoc]; rfl
  · simp only [Record.sbZ₂, Record.sbY₁, Record.sbRest₂, List.map_append, List.append_assoc]; rfl

end Record


theorem itemWordBy_length (ws : WordProgram) (inv : ℕ → Bool) (it : RItem) :
    (itemWordBy ws inv it).length = (ws.word it.node).length := by
  unfold itemWordBy crossWord
  rcases it with ⟨key, _ | _ | _, node⟩ <;> simp only [] <;> (try split) <;> (try split) <;> simp [WordNode.dualWord]

section Pipe

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {d : ℕ}

/-- **The merged content with its form, item by item** (proof of Lemma 14.23, `Boxes`): when the removed crossings
find their two sides next to each other in the merged reading before the normal forms, the pipeline keeps the
invariants of the expressions, and its content reads the strings of the items of the merged reading without the
removed crossings; the letters of the closings fit (`SbClosesFit`). -/
theorem sbPipe_words_sb (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (hI : RunInv K r) (hfs : r.FormsSound K Kt)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (hFS : SBFaceShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hfit : SbClosesItems (r.sb d).program (r.sbV d) (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)) :
    (r.sbPipe d ops).GState K Kt letters (kbank K) (kgen K) ∧
      (r.sbPipe d ops).FaceW K 0 ((stubsFilter (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)).map (r.sbV d)) ∧
      (∃ more : WordProgram, (r.sbPipe d ops).program = (r.sb d).program ++ more) ∧
      SbClosesFit (r.sb d).program (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
        ((r.sbReading₀ d).flatMap (r.sbV d)) := by
  have hV : ∀ x ∈ r.sbReading₀ d, (r.sbV d x).length = ((r.sb d).program.word x.node).length :=
    fun x _ => itemWordBy_length _ _ _
  obtain ⟨g, f, p⟩ := sbPipe_words hK hdim PL ops hrot M hbl hI hfs hon hFS (r.sbV d)
    (Record.sb_pre_coarse hI d hFS hR₁ hR₂) hV hfit
  exact ⟨g, f, p, SbClosesItems.fit _ _ hfit hV⟩

end Pipe

end SymPlGH.Paper.Section14Record
