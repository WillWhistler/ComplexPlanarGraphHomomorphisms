module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeSbRuns
public import SymPlGH.Paper.Section14RecordMoveShadedMergedWords
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCloseOK

/-!
# The merged reading of the shaded bigon after the last rotation (proof of Lemma 14.23)

The reading of the two faces across the bigon on the record before the juxtaposition, juxtaposed and rotated past
the far side of `2b` and the rest of the entry of `P_x` (`Record.sbMergedRot`), is the merged reading before the
normal forms (`Record.sbReading₀`, `Record.sbMergedRot_eq`): the old items are re-keyed alike by the re-rooting
(`Record.sbRr_relabel`), the items of the grafts not at all (`Record.relabel_ghost`), the graft at `P_x` reads the
near side of `2b`, the trees of the left side and the far side of `2b` (`Record.sb_xg_ritems`). Its items lie on the
program of the move (`Record.sbReading₀_node_lt`), and the removed crossings standing in blocks in it close at their
sides (`sbMergeCloses_of_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- **The removed crossings standing in blocks close at their sides.** -/
theorem sbMergeCloses_of_blocks (s : Record) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem), (l.map Prod.fst).Nodup →
      (∀ x ∈ l, (x.1, x.2.1) ∈ Record.crossingItems s) →
      (∀ i (hi : i < l.length), CloseBlock l[i] ((l.take i).map Prod.fst) its) →
      SbMergeCloses s l its
  | [], _, _, _, _ => trivial
  | x :: rest, its, hnd, hcr, hblk => by
    have h0 := hblk 0 (by simp)
    simp only [List.getElem_cons_zero, List.take_zero, List.map_nil] at h0
    obtain ⟨A, B, C, rfl, hk, hB⟩ := h0
    have hB0 : B = [] := List.eq_nil_iff_forall_not_mem.mpr fun it h => by simpa using hB it h
    subst hB0
    have hkA : ∀ a ∈ A, a.key ≠ x.1 := fun a ha => hk a (by simp [ha])
    have hkC : ∀ a ∈ C, a.key ≠ x.1 := fun a ha => hk a (by simp [ha])
    have hfil : (A ++ nearI x :: ([] ++ farI x :: C)).filter (fun it => decide (it.key ≠ x.1)) = A ++ C := by
      rw [List.filter_append, List.filter_cons_of_neg (by simp [nearI]), List.nil_append,
        List.filter_cons_of_neg (by simp [farI]), filter_key_ne hkA, filter_key_ne hkC]
    obtain ⟨key, p, inv⟩ := x
    refine ⟨A, C, by simp [nearI, farI], hkA, hkC, hcr _ List.mem_cons_self, ?_⟩
    have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    have hx : key ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    refine sbMergeCloses_of_blocks s rest (A ++ C) hnd' (fun y hy => hcr y (List.mem_cons_of_mem _ hy))
      fun i hi => ?_
    have h₁ := hblk (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons] at h₁
    have hxy : rest[i].1 ≠ key := fun e => hx (e ▸ List.mem_map_of_mem (List.getElem_mem hi))
    have h₂ := CloseBlock.filter (y := (key, p, inv)) h₁ hxy
    rwa [hfil] at h₂

/-- The nodes of the graft at `Q_y`: of a tree of the stretch, or of the left side. -/
theorem ygR_node : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ it ∈ (ygR fs keys nodes).ritems, (∃ f ∈ fs, it ∈ f.2.ritems) ∨ some it.node ∈ nodes
  | [], _, _, it, h => by simp [ygR, RTree.ritems, RForest.ritems] at h
  | f :: fs, keys, nodes, it, h => by
    by_cases hf : f.1 = true
    · have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by
        simp [ygR, hf]
      rw [e] at h
      simp only [RTree.ritems, RForest.ritems, List.append_nil, List.mem_append] at h
      rcases h with h | h
      · exact .inl ⟨f, List.mem_cons_self .., h⟩
      · rcases ygR_node fs keys nodes it h with ⟨g, hg, h'⟩ | h'
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
        · exact .inr h'
    · have hf' : f.1 = false := by simpa using hf
      have tail : ∀ it ∈ (ygR fs keys.tail nodes.tail).ritems, (∃ g ∈ f :: fs, it ∈ g.2.ritems) ∨
          some it.node ∈ nodes := by
        intro it h
        rcases ygR_node fs keys.tail nodes.tail it h with ⟨g, hg, h'⟩ | h'
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
        · exact .inr (List.mem_of_mem_tail h')
      cases hn : nodes.headD none with
      | none =>
        have e : ygR (f :: fs) keys nodes = ygR fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf', hn]
        rw [e] at h; exact tail it h
      | some p =>
        have e : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
          rw [List.headD_eq_head?_getD] at hn; simp [ygR, hf', hn]
        have hp : some p ∈ nodes := by
          cases nodes with
          | nil => simp at hn
          | cons a l => simp at hn; simp [hn]
        rw [e] at h
        simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
        rcases h with rfl | h | rfl
        · exact .inr hp
        · exact tail it h
        · exact .inr hp

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **The merged reading before the normal forms by its parts.** -/
theorem sbReading₀_split (hFS : SBFaceShape r d) :
    r.sbReading₀ d = (r.sbZ₂ d ++ r.sbRotO₂ d).map (r.sbRR d) ++ ((r.sbParts d).yg.ritems.map (r.sbRR d) ++
      ((r.sbY₁ d ++ r.sbRotO₁ d).map (r.sbRR d) ++ ((r.sbParts d).xg.ritems.map (r.sbRR d) ++
        (r.sbRest₂ d).map (r.sbRR d)))) := by
  have h₁ : r.sbF₁ d ∈ r.faces := sbF₁_mem hFS
  have h₂ : r.sbF₂ d ∈ r.faces := sbF₂_mem hFS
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
  rw [e₀]
  simp only [sbZ₂, sbRotO₂, sbY₁, sbRotO₁, sbRest₂, List.map_append, List.append_assoc]
  rfl

/-- **The items of the grafts are not relabelled by the re-rooting.** -/
theorem relabel_ghost {it : RItem}
    (h : 2 * r.sbKeyBound ≤ it.key ∨ ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, it.key ∈ f.2.keys) :
    relabel r.sbKeyBound (r.sbRrKeys d) it = it := by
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
  unfold relabel
  rw [if_neg (by rw [sbRrKeys_iff]; simp [h₁, h₂])]

omit hI in
/-- **The graft at `P_x` reads the near side of `2b`, the trees of the left side and the far side of `2b`.** -/
theorem sb_xg_ritems :
    (r.sbParts d).xg.ritems = r.sbSide2b d false ++ r.sbLeftItems d ++ r.sbSide2b d true := by
  have hxg : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  rw [hxg]
  unfold sbSide2b sbLeftItems sbJI
  cases (r.sbParts d).sI.1 with
  | none => simp [xgR, RTree.ritems, RForest.ritems_ofListS', List.flatMap_map]
  | some p => simp [xgR, RTree.ritems, RForest.ritems_ofListS', List.flatMap_map]

omit hI in
theorem sb_yg_ritems : (r.sbParts d).yg.ritems =
    sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 ++
      sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 :=
  ygR_ritems _ _ _

/-- **The merged reading after the last rotation is the merged reading before the normal forms** (see the head of
the file). -/
theorem sbMergedRot_eq (h : SBShape r d) (hFS : SBFaceShape r d) : r.sbMergedRot d = r.sbReading₀ d := by
  rw [sbReading₀_split hI d hFS]
  -- the old items
  have h₁ : r.sbF₁ d ∈ r.faces := sbF₁_mem hFS
  have h₂ : r.sbF₂ d ∈ r.faces := sbF₂_mem hFS
  have hall : ∀ f ∈ r.faces, ∀ x ∈ f.2.1.flatten, x ∈ r.allItems := fun f hf x hx =>
    List.mem_flatMap.mpr ⟨f, hf, hx⟩
  have hsub : ∀ (E : List (List RItem)) (i n : ℕ) x, (x ∈ (E.take i).reverse.flatten ∨
      x ∈ (E.drop (i + 1)).reverse.flatten ∨ x ∈ (E.getD i []).drop n) → x ∈ E.flatten := by
    intro E i n x hx
    have hj : ∀ y, y ∈ E.getD i [] → y ∈ E.flatten := fun y hy => by
      by_cases hlt : i < E.length
      · rw [List.getD_eq_getElem _ _ hlt] at hy
        exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, hy⟩
      · rw [List.getD_eq_default _ _ (by omega)] at hy; simp at hy
    rcases hx with hx | hx | hx
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_take (List.mem_reverse.mp hl), hx⟩
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hx⟩
    · exact hj x (List.mem_of_mem_drop hx)
  have hold : ∀ l : List RItem, (∀ x ∈ l, x ∈ r.allItems) →
      l.map (relabel r.sbKeyBound (r.sbRrKeys d)) = l.map (r.sbRR d) := fun l hl =>
    List.map_congr_left fun x hx => Record.sbRr_relabel hI h (hl x hx)
  have o₂ := hold (r.sbZ₂ d ++ r.sbRotO₂ d) fun x hx => hall _ h₂ x (by
    unfold sbZ₂ sbRotO₂ at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hsub _ _ 0 x (.inl hx)
    · exact hsub _ _ 0 x (.inr (.inl hx)))
  have o₁ := hold (r.sbY₁ d ++ r.sbRotO₁ d) fun x hx => hall _ h₁ x (by
    unfold sbY₁ sbRotO₁ at hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hsub _ _ _ x (.inr (.inr hx))
    · exact hsub _ _ 0 x (.inl hx)
    · exact hsub _ _ 0 x (.inr (.inl hx)))
  have oR := hold (r.sbRest₂ d) fun x hx => hall _ h₂ x (hsub _ _ _ x (.inr (.inr hx)))
  -- the items of the grafts
  have hJI : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, f.2 ∈ r.rtrees := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact r.mem_rtrees_of_lookup _ f h
    · exact r.mem_rtrees_of_lookup _ f h
  have hlenL : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
    have h' := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
    have h'' : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := h'
    rw [List.length_map, List.length_range, h'']
  have gy : ∀ it ∈ (r.sbParts d).yg.ritems, 2 * r.sbKeyBound ≤ it.key ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, it.key ∈ f.2.keys := by
    intro it hit
    rcases ygR_key _ _ _ hlenL it hit with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h; exact .inl (by rw [← hi]; omega)
    · exact .inr h
  have gx : ∀ it ∈ (r.sbParts d).xg.ritems, 2 * r.sbKeyBound ≤ it.key ∨
      ∃ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, it.key ∈ f.2.keys := by
    intro it hit
    rcases xgR_key _ _ _ it hit with h | h
    · exact .inl (by rw [h])
    · exact .inr h
  have ghost : ∀ l : List RItem, (∀ x ∈ l, x ∈ (r.sbParts d).yg.ritems ∨ x ∈ (r.sbParts d).xg.ritems) →
      l.map (relabel r.sbKeyBound (r.sbRrKeys d)) = l := fun l hl => by
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun x hx => ?_
    rcases hl x hx with hx | hx
    · exact relabel_ghost hI d (gy x hx)
    · exact relabel_ghost hI d (gx x hx)
  have ryg : (r.sbParts d).yg.ritems.map (r.sbRR d) = (r.sbParts d).yg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).yg.ritems]
    exact List.map_congr_left fun it hit => Record.sbRR_ghost hI d (gy it hit)
  have rxg : (r.sbParts d).xg.ritems.map (r.sbRR d) = (r.sbParts d).xg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).xg.ritems]
    exact List.map_congr_left fun it hit => Record.sbRR_ghost hI d (gx it hit)
  rw [ryg, rxg, sb_yg_ritems, sb_xg_ritems, ← o₂, ← o₁, ← oR]
  have gN := ghost (sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1) fun x hx =>
    .inl (by rw [sb_yg_ritems]; exact List.mem_append_left _ hx)
  have gF := ghost (sbStretchFar (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1) fun x hx =>
    .inl (by rw [sb_yg_ritems]; exact List.mem_append_right _ hx)
  have gS₀ := ghost (r.sbSide2b d false) fun x hx =>
    .inr (by rw [sb_xg_ritems]; simp [hx])
  have gS₁ := ghost (r.sbSide2b d true) fun x hx =>
    .inr (by rw [sb_xg_ritems]; simp [hx])
  have gL := ghost (r.sbLeftItems d) fun x hx =>
    .inr (by rw [sb_xg_ritems]; simp [hx])
  unfold sbMergedRot sbRead₂' sbRead₁ sbRotIts
  simp only [List.map_append, gN, gF, gS₀, gS₁, gL, List.append_assoc]

/-- **The items of the merged reading lie on the program of the move.** -/
theorem sbReading₀_node_lt (hFS : SBFaceShape r d) : ∀ x ∈ r.sbReading₀ d, x.node < (r.sb d).program.length := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends hI d).program
  have hrl : r.program.length ≤ (r.sb d).program.length := by rw [hmore, List.length_append]; omega
  have h₁ : r.sbF₁ d ∈ r.faces := sbF₁_mem hFS
  have h₂ : r.sbF₂ d ∈ r.faces := sbF₂_mem hFS
  have hall : ∀ f ∈ r.faces, ∀ x ∈ f.2.1.flatten, x ∈ r.allItems := fun f hf x hx =>
    List.mem_flatMap.mpr ⟨f, hf, hx⟩
  have hsub : ∀ (E : List (List RItem)) (i n : ℕ) x, (x ∈ (E.take i).reverse.flatten ∨
      x ∈ (E.drop (i + 1)).reverse.flatten ∨ x ∈ (E.getD i []).drop n) → x ∈ E.flatten := by
    intro E i n x hx
    have hj : ∀ y, y ∈ E.getD i [] → y ∈ E.flatten := fun y hy => by
      by_cases hlt : i < E.length
      · rw [List.getD_eq_getElem _ _ hlt] at hy
        exact List.mem_flatten.mpr ⟨_, List.getElem_mem hlt, hy⟩
      · rw [List.getD_eq_default _ _ (by omega)] at hy; simp at hy
    rcases hx with hx | hx | hx
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_take (List.mem_reverse.mp hl), hx⟩
    · obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      exact List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hx⟩
    · exact hj x (List.mem_of_mem_drop hx)
  have old : ∀ y, y ∈ r.allItems → (r.sbRR d y).node < (r.sb d).program.length := fun y hy => by
    rw [sbRR_node]; have := Record.item_node_lt hI hy; omega
  have tree : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ y ∈ f.2.ritems, y.node < (r.sb d).program.length :=
    fun f hf y hy => by have := (RTree.mem_ritems f.2 (Record.sb_JI_fine hI d f hf).1 y hy).2; omega
  have ghost : ∀ y, y ∈ (r.sbParts d).yg.ritems ∨ y ∈ (r.sbParts d).xg.ritems →
      (r.sbRR d y).node < (r.sb d).program.length := by
    intro y hy
    rw [sbRR_node]
    rcases hy with hy | hy
    · rcases ygR_node _ _ _ y hy with ⟨f, hf, hyf⟩ | hn
      · exact tree f hf y hyf
      · obtain ⟨-, -, hL⟩ := Record.sb_sL_spec hI d
        obtain ⟨-, -, -, ⟨m₁, e₁⟩⟩ := Record.sb_sLL_spec hI d
        obtain ⟨m₂, e₂⟩ := Record.sb_program_grow_sLL hI d
        have := hL _ hn
        rw [e₂, e₁]; simp; omega
    · rw [sb_xg_ritems] at hy
      unfold sbSide2b at hy
      cases hs : (r.sbParts d).sI.1 with
      | none =>
        rw [hs] at hy; simp only [List.nil_append, List.append_nil] at hy
        unfold sbLeftItems at hy
        obtain ⟨f, hf, hyf⟩ := List.mem_flatMap.mp hy
        exact tree f (List.mem_filter.mp hf).1 y hyf
      | some p =>
        rw [hs] at hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with (rfl | hy) | rfl
        · exact Record.sb_pI_lt hI d p hs
        · unfold sbLeftItems at hy
          obtain ⟨f, hf, hyf⟩ := List.mem_flatMap.mp hy
          exact tree f (List.mem_filter.mp hf).1 y hyf
        · exact Record.sb_pI_lt hI d p hs
  intro x hx
  rw [sbReading₀_split hI d hFS] at hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · refine old y (hall _ h₂ y ?_)
    unfold sbZ₂ sbRotO₂ at hy
    rcases hy with hy | hy
    · exact hsub _ _ 0 y (.inl hy)
    · exact hsub _ _ 0 y (.inr (.inl hy))
  · exact ghost y (.inl hy)
  · refine old y (hall _ h₁ y ?_)
    unfold sbY₁ sbRotO₁ at hy
    simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hsub _ _ _ y (.inr (.inr hy))
    · exact hsub _ _ 0 y (.inl hy)
    · exact hsub _ _ 0 y (.inr (.inl hy))
  · exact ghost y (.inr hy)
  · exact old y (hall _ h₂ y (hsub _ _ _ y (.inr (.inr hy))))

end Record

end SymPlGH.Paper.Section14Record
