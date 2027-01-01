module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsBlock

/-!
# The strings of the grafts of the shaded doubled leaf (proof of Lemma 14.23, `Boxes`)

On the program of the normal forms, the contour of the graft at `P_x` reads the string `i` of `I`, the string `l` of
the trees of the left side and the dual of `i` (`Record.sl_xg_words`); the contour of the graft at `Q_y` reads the
strings of the trees of `J I` and the dual of `l` (`Record.sl_yg_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem RForest.contour_ofListS_sl : ∀ ts : List RTree,
    (RForest.ofListS ts).contour = ts.flatMap RTree.contour
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.contour, RForest.contour_ofListS_sl ts]

theorem itemsString_append_sl (ws : WordProgram) (a b : List (ℕ × Bool)) :
    itemsString ws (a ++ b) = itemsString ws a ++ itemsString ws b := by
  simp [itemsString, List.flatMap_append]

theorem stretchContour_lefts_map (fs : List (Bool × RTree)) :
    ((fs.filter fun f => !f.1).map Prod.snd).flatMap RTree.contour = stretchContour (fs.filter fun f => !f.1) := by
  simp [stretchContour, List.flatMap_map]

/-- **The graft at `Q_y` reads the strings of its trees and the duals of those of the trees of the left side.** -/
theorem ygR_words (W ws₀ : WordProgram) (hlow : ∀ x : ℕ × Bool, x.1 < ws₀.length → crossWord W x.1 x.2 =
      crossWord ws₀ x.1 x.2) : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < ws₀.length) → LeftNodesOK W ws₀ fs nodes →
    itemsString W (ygR fs keys nodes).contour = itemsString W (stretchContour fs) ++
      WordNode.dualWord (itemsString W (stretchContour (fs.filter fun f => !f.1)))
  | [], _, _, _, _ => by simp [ygR, RTree.contour, RForest.contour, stretchContour, itemsString, WordNode.dualWord]
  | f :: fs, keys, nodes, hb, hok => by
    have hb' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < ws₀.length := fun g hg => hb g (List.mem_cons_of_mem _ hg)
    have hSC : stretchContour (f :: fs) = f.2.contour ++ stretchContour fs := by simp [stretchContour]
    by_cases hf : f.1 = true
    · simp only [LeftNodesOK, hf, ite_true] at hok
      have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by
        simp [ygR, hf]
      have hL : (f :: fs).filter (fun f => !f.1) = fs.filter (fun f => !f.1) := by simp [List.filter_cons, hf]
      rw [e, hL, hSC]
      simp only [RTree.contour, RForest.contour, List.append_nil, itemsString_append_sl]
      rw [ygR_words W ws₀ hlow fs keys nodes hb' hok, List.append_assoc]
    · have hf' : f.1 = false := by simpa using hf
      simp only [LeftNodesOK, hf, Bool.false_eq_true, ite_false] at hok
      obtain ⟨hnode, hok'⟩ := hok
      have ih := ygR_words W ws₀ hlow fs keys.tail nodes.tail hb' hok'
      rw [stretchContour_lefts_cons f fs hf', hSC]
      revert hnode
      cases hn : nodes.headD none with
      | none =>
        intro hc
        have e : ygR (f :: fs) keys nodes = ygR fs keys.tail nodes.tail := by
          simp only [ygR, hf', Bool.false_eq_true, ite_false]; rw [hn]
        rw [e, hc, ih]; rfl
      | some p =>
        rintro ⟨hp, hw⟩
        have e : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
          simp only [ygR, hf', Bool.false_eq_true, ite_false]; rw [hn]
        have hfw : itemsString W f.2.contour = W.word p := by
          rw [hw, itemsString, itemsString]
          exact List.flatMap_congr fun x hx => hlow x (hb f List.mem_cons_self x hx)
        rw [e]
        have hc : (RTree.crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail)).contour =
            [(p, false)] ++ (ygR fs keys.tail nodes.tail).contour ++ [(p, true)] := by simp [RTree.contour]
        have h1 : itemsString W [(p, false)] = W.word p := by simp [itemsString, crossWord]
        have h2 : itemsString W [(p, true)] = WordNode.dualWord (W.word p) := by simp [itemsString, crossWord]
        rw [hc, itemsString_append_sl, itemsString_append_sl, ih, h1, h2, itemsString_append_sl, itemsString_append_sl, hfw, dualWord_append_sl]
        simp only [List.append_assoc]

theorem dualList_append_sl (a b : List (ℕ × Bool)) : dualList (a ++ b) = dualList b ++ dualList a := by
  simp [dualList]

theorem itemsString_dualList_sl (W : WordProgram) :
    ∀ l : List (ℕ × Bool), itemsString W (dualList l) = WordNode.dualWord (itemsString W l)
  | [] => rfl
  | x :: l => by
    rw [show dualList (x :: l) = dualList l ++ [(x.1, !x.2)] by simp [dualList], itemsString_append_sl,
      itemsString_dualList_sl W l]
    simp only [itemsString, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [dualWord_append_sl, ← dualWord_crossWord_sl]

theorem flatten_dualList_sl (W : WordProgram) (l : List (ℕ × Bool)) :
    ((dualList l).map fun x => crossWord W x.1 x.2).flatten = WordNode.dualWord (itemsString W l) := by
  rw [← itemsString_dualList_sl W l, itemsString, List.flatMap_def]

theorem flatten_map_cw (W : WordProgram) (l : List (ℕ × Bool)) :
    (l.map fun x => crossWord W x.1 x.2).flatten = itemsString W l := by
  rw [itemsString, List.flatMap_def]

/-- **The graft at `Q_y` merges the entries of the contours of its trees and the dual entries of the trees of the
left side.** -/
theorem ygR_coarse_entries (W ws₀ : WordProgram) (hlow : ∀ x : ℕ × Bool, x.1 < ws₀.length → crossWord W x.1 x.2 =
      crossWord ws₀ x.1 x.2) : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    (∀ f ∈ fs, ∀ x ∈ f.2.contour, x.1 < ws₀.length) → LeftNodesOK W ws₀ fs nodes →
    Coarsens ((stretchContour fs).map (fun x => crossWord W x.1 x.2) ++
        (dualList (stretchContour (fs.filter fun f => !f.1))).map (fun x => crossWord W x.1 x.2))
      ((ygR fs keys nodes).contour.map fun x => crossWord W x.1 x.2)
  | [], _, _, _, _ => by
    simpa [ygR, RTree.contour, RForest.contour, stretchContour, dualList] using Coarsens.nil
  | f :: fs, keys, nodes, hb, hok => by
    have hb' : ∀ g ∈ fs, ∀ x ∈ g.2.contour, x.1 < ws₀.length := fun g hg => hb g (List.mem_cons_of_mem _ hg)
    have hSC : stretchContour (f :: fs) = f.2.contour ++ stretchContour fs := by simp [stretchContour]
    by_cases hf : f.1 = true
    · simp only [LeftNodesOK, hf, ite_true] at hok
      have e : ygR (f :: fs) keys nodes = .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil)) := by
        simp [ygR, hf]
      have hL : (f :: fs).filter (fun f => !f.1) = fs.filter (fun f => !f.1) := by simp [hf]
      rw [e, hL, hSC]
      simp only [RTree.contour, RForest.contour, List.append_nil, List.map_append, List.append_assoc]
      exact (Coarsens.refl _).append (by
        simpa [List.map_append] using ygR_coarse_entries W ws₀ hlow fs keys nodes hb' hok)
    · have hf' : f.1 = false := by simpa using hf
      simp only [LeftNodesOK, hf, Bool.false_eq_true, ite_false] at hok
      obtain ⟨hnode, hok'⟩ := hok
      have ih := ygR_coarse_entries W ws₀ hlow fs keys.tail nodes.tail hb' hok'
      rw [stretchContour_lefts_cons f fs hf', hSC, dualList_append_sl]
      revert hnode
      cases hn : nodes.headD none with
      | none =>
        intro hc
        have e : ygR (f :: fs) keys nodes = ygR fs keys.tail nodes.tail := by
          simp only [ygR, hf', Bool.false_eq_true, ite_false]; rw [hn]
        rw [e, hc]
        simpa [dualList] using ih
      | some p =>
        rintro ⟨hp, hw⟩
        have e : ygR (f :: fs) keys nodes = .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail) := by
          simp only [ygR, hf', Bool.false_eq_true, ite_false]; rw [hn]
        have hfw : itemsString W f.2.contour = W.word p := by
          rw [hw, itemsString, itemsString]
          exact List.flatMap_congr fun x hx => hlow x (hb f List.mem_cons_self x hx)
        rw [e]
        have hc : (RTree.crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail)).contour =
            [(p, false)] ++ (ygR fs keys.tail nodes.tail).contour ++ [(p, true)] := by simp [RTree.contour]
        rw [hc]
        have h1 := Coarsens.single (f.2.contour.map fun x => crossWord W x.1 x.2)
        rw [flatten_map_cw, hfw] at h1
        have h2 := Coarsens.single ((dualList f.2.contour).map fun x => crossWord W x.1 x.2)
        rw [flatten_dualList_sl, hfw] at h2
        have := (h1.append ih).append h2
        simpa [List.map_append, List.append_assoc, crossWord] using this


namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

theorem sl_low_word (x : ℕ × Bool) (hx : x.1 < r.program.length) :
    crossWord (r.slProgram d) x.1 x.2 = crossWord r.program x.1 x.2 := by
  obtain ⟨m, hm⟩ := sl_program_ext hI d
  rw [hm, crossWord_grow_sl _ _ hx]

theorem sl_JI_contour_below : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I, ∀ x ∈ f.2.contour, x.1 < r.program.length :=
  fun f hf => RTree.contour_below f.2 (Record.sb_JI_fine hI d f hf).1

theorem sl_stretch_string {fs : List (Bool × RTree)} (hfs : ∀ f ∈ fs, f.2 ∈ r.rtrees) :
    ((stretchItemsOf fs).map fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2).flatten =
      itemsString (r.slProgram d) (stretchContour fs) := by
  rw [sl_stretch_words hI d hfs, itemsString, List.flatMap_def]

/-- **The contour of the graft at `Q_y` reads `j i` and the dual of `l`.** -/
theorem sl_yg_words :
    itemsString (r.slProgram d) (r.sbParts d).yg.contour =
      itemsString (r.slProgram d) (stretchContour (r.sbParts d).J) ++
        itemsString (r.slProgram d) (stretchContour (r.sbParts d).I) ++
        WordNode.dualWord (itemsString (r.slProgram d)
          (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1))) := by
  have h := ygR_words (r.slProgram d) r.program (sl_low_word hI d) ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i)
    (r.sbParts d).sL.1 (sl_JI_contour_below hI d) (sl_leftNodes_ok hI d)
  rw [show (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
    ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 from rfl, h]
  simp [stretchContour, List.flatMap_append, itemsString_append_sl]

/-- **The contour of the graft at `P_x` reads `i`, `l` and the dual of `i`.** -/
theorem sl_xg_words :
    itemsString (r.slProgram d) (r.sbParts d).xg.contour =
      itemsString (r.slProgram d) (stretchContour (r.sbParts d).I) ++
        itemsString (r.slProgram d) (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)) ++
        WordNode.dualWord (itemsString (r.slProgram d) (stretchContour (r.sbParts d).I)) := by
  have hx : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  have hL : (RForest.ofListS ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map Prod.snd)).contour =
      stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) := by
    rw [RForest.contour_ofListS_sl, stretchContour_lefts_map]
  rw [hx]
  cases hs : (r.sbParts d).sI.1 with
  | none =>
    have h0 : stretchContour (r.sbParts d).I = [] := sb_sI_none hI d hs
    simp only [xgR, RTree.contour, hL, h0]
    simp [itemsString, WordNode.dualWord]
  | some p =>
    have hfs : ∀ f ∈ (r.sbParts d).I, f.2 ∈ r.rtrees := r.mem_rtrees_of_lookup _
    have hc : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
      intro x hx'
      obtain ⟨f, hf, hx'⟩ := List.mem_flatMap.mp hx'
      exact RTree.contour_below f.2 (hI.treesBelow f.2 (hfs f hf)) x hx'
    obtain ⟨-, -, hP, hw, -⟩ := pushAll_spec hI.backward (stretchContour (r.sbParts d).I) hc
    have hsI : (r.sbParts d).sI = pushAll r.program (stretchContour (r.sbParts d).I) := rfl
    rw [← hsI, hs] at hP hw
    obtain ⟨-, -, ⟨m₂, e₂⟩, -⟩ := Record.sb_sLL_spec hI d
    obtain ⟨m₃, e₃⟩ := sl_program_sLL hI d
    have hword0 : (r.slProgram d).word p = itemsString r.program (stretchContour (r.sbParts d).I) := by
      rw [e₃, e₂, List.append_assoc, WordProgram.word_append _ _ (hP p rfl)]; exact hw
    have hword : (r.slProgram d).word p = itemsString (r.slProgram d) (stretchContour (r.sbParts d).I) := by
      rw [hword0, itemsString, itemsString]
      exact List.flatMap_congr fun x hx' => (sl_low_word hI d x (hc x hx')).symm
    have hc' : (RTree.crossing (2 * r.sbKeyBound) p true (.equality (RForest.ofListS
        ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map Prod.snd)))).contour =
        [(p, false)] ++ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) ++ [(p, true)] := by
      simp only [RTree.contour, Bool.not_true, hL]; rfl
    simp only [xgR]
    rw [hc', itemsString_append_sl, itemsString_append_sl]
    have h1 : itemsString (r.slProgram d) [(p, false)] = (r.slProgram d).word p := by simp [itemsString, crossWord]
    have h2 : itemsString (r.slProgram d) [(p, true)] = WordNode.dualWord ((r.slProgram d).word p) := by
      simp [itemsString, crossWord]
    rw [h1, h2, hword]

/-- **The contour of the closed tree of the leaf after the block `V`, read backwards**: the strings of the
stretches and of the trees of the left side, as the face after the move reads them. -/
theorem sl_drop_words :
    WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d))) =
      if r.graph.slSide d then
        itemsString (r.slProgram d) (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)) ++
          WordNode.dualWord (itemsString (r.slProgram d) (stretchContour (r.sbParts d).I))
      else itemsString (r.slProgram d) (stretchContour (r.sbParts d).I) ++
          WordNode.dualWord (itemsString (r.slProgram d)
            (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1))) := by
  set T := (if r.graph.slSide d then (r.slParts d).vy else (r.slParts d).vx).1.2 with hTdef
  set g := if r.graph.slSide d then (r.slParts d).yg else (r.slParts d).xg with hg
  set k := if r.graph.slSide d then ygNearCount (r.slParts d).J (r.slParts d).sL.1
    else if (r.slParts d).sI.1.isSome then 1 else 0 with hk
  have hD : (r.slTu₀ d).contour.drop (r.slCntU d) = g.contour.drop k := by
    unfold Record.slCntU Record.slTu₀
    rw [← hTdef]
    simp only [closedWith, RTree.contour, RForest.contour, List.append_nil]
    rw [List.drop_length_add_append]
  have hsplit : itemsString (r.slProgram d) g.contour =
      itemsString (r.slProgram d) (g.contour.take k) ++ itemsString (r.slProgram d) (g.contour.drop k) := by
    rw [← itemsString_append_sl, List.take_append_drop]
  have htake : ∀ (X : List (Bool × RTree)), (∀ f ∈ X, f.2 ∈ r.rtrees) →
      Coarsens ((stretchItemsOf X).map fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2)
        ((g.contour.take k).map fun x => crossWord (r.slProgram d) x.1 x.2) →
      itemsString (r.slProgram d) (g.contour.take k) = itemsString (r.slProgram d) (stretchContour X) := by
    intro X hX hco
    obtain ⟨B, h₁, h₂⟩ := hco
    rw [← sl_stretch_string hI d hX, h₁, itemsString, List.flatMap_def, h₂, List.flatten_flatten]
  rw [hD]
  by_cases hs : r.graph.slSide d = true
  · have hgs : g = (r.sbParts d).yg := by rw [hg]; simp [hs]; rfl
    have hks : k = ygNearCount (r.sbParts d).J (r.sbParts d).sL.1 := by rw [hk]; simp [hs]; rfl
    have ht := htake _ (r.mem_rtrees_of_lookup _) (by rw [hgs, hks]; exact sl_yg_block hI d)
    rw [hgs] at hsplit ht ⊢
    rw [sl_yg_words hI d, ht, List.append_assoc] at hsplit
    have hdrop := (List.append_cancel_left hsplit).symm
    rw [hdrop, dualWord_append_sl, dualWord_dualWord_sb]
    simp [hs]
  · have hs' : r.graph.slSide d = false := by simpa using hs
    have hgs : g = (r.sbParts d).xg := by rw [hg]; simp [hs']; rfl
    have hks : k = if (r.sbParts d).sI.1.isSome then 1 else 0 := by rw [hk]; simp [hs']; rfl
    have ht := htake _ (r.mem_rtrees_of_lookup _) (by rw [hgs, hks]; exact sl_xg_block hI d)
    rw [hgs] at hsplit ht ⊢
    rw [sl_xg_words hI d, ht, List.append_assoc] at hsplit
    have hdrop := (List.append_cancel_left hsplit).symm
    rw [hdrop, dualWord_append_sl, dualWord_dualWord_sb]
    simp [hs']

/-- The node of the string of `I` reads, on the program of the normal forms, the string of the contour of `I`. -/
theorem sl_sI_word {p : ℕ} (hs : (r.sbParts d).sI.1 = some p) :
    p < (r.slProgram d).length ∧
      (r.slProgram d).word p = itemsString (r.slProgram d) (stretchContour (r.sbParts d).I) := by
  have hfs : ∀ f ∈ (r.sbParts d).I, f.2 ∈ r.rtrees := r.mem_rtrees_of_lookup _
  have hc : ∀ x ∈ stretchContour (r.sbParts d).I, x.1 < r.program.length := by
    intro x hx'
    obtain ⟨f, hf, hx'⟩ := List.mem_flatMap.mp hx'
    exact RTree.contour_below f.2 (hI.treesBelow f.2 (hfs f hf)) x hx'
  obtain ⟨-, -, hP, hw, -⟩ := pushAll_spec hI.backward (stretchContour (r.sbParts d).I) hc
  have hsI : (r.sbParts d).sI = pushAll r.program (stretchContour (r.sbParts d).I) := rfl
  rw [← hsI, hs] at hP hw
  obtain ⟨-, -, ⟨m₂, e₂⟩, -⟩ := Record.sb_sLL_spec hI d
  obtain ⟨m₃, e₃⟩ := sl_program_sLL hI d
  have hpl := hP p rfl
  refine ⟨by rw [e₃, e₂]; simp; omega, ?_⟩
  have hword0 : (r.slProgram d).word p = itemsString r.program (stretchContour (r.sbParts d).I) := by
    rw [e₃, e₂, List.append_assoc, WordProgram.word_append _ _ hpl]; exact hw
  rw [hword0, itemsString, itemsString]
  exact List.flatMap_congr fun x hx' => (sl_low_word hI d x (hc x hx')).symm

/-- **The graft at `P_x` merges the entries of `I`, those of the trees of the left side, and the dual entries of
`I`.** -/
theorem sl_xg_coarse_entries :
    Coarsens ((stretchContour (r.sbParts d).I).map (fun x => crossWord (r.slProgram d) x.1 x.2) ++
        (stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1)).map
          (fun x => crossWord (r.slProgram d) x.1 x.2) ++
        (dualList (stretchContour (r.sbParts d).I)).map (fun x => crossWord (r.slProgram d) x.1 x.2))
      ((r.sbParts d).xg.contour.map fun x => crossWord (r.slProgram d) x.1 x.2) := by
  have hx : (r.sbParts d).xg = xgR (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  have hL : (RForest.ofListS ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map Prod.snd)).contour =
      stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) := by
    rw [RForest.contour_ofListS_sl, stretchContour_lefts_map]
  rw [hx]
  cases hs : (r.sbParts d).sI.1 with
  | none =>
    have h0 : stretchContour (r.sbParts d).I = [] := sb_sI_none hI d hs
    simp only [xgR, RTree.contour, hL, h0]
    simpa [dualList] using Coarsens.refl _
  | some p =>
    obtain ⟨-, hword⟩ := sl_sI_word hI d hs
    have hc' : (RTree.crossing (2 * r.sbKeyBound) p true (.equality (RForest.ofListS
        ((((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).map Prod.snd)))).contour =
        [(p, false)] ++ stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) ++ [(p, true)] := by
      simp only [RTree.contour, Bool.not_true, hL]; rfl
    simp only [xgR]
    rw [hc']
    have h1 := Coarsens.single ((stretchContour (r.sbParts d).I).map fun x => crossWord (r.slProgram d) x.1 x.2)
    rw [flatten_map_cw, ← hword] at h1
    have h2 := Coarsens.single ((dualList (stretchContour (r.sbParts d).I)).map
      fun x => crossWord (r.slProgram d) x.1 x.2)
    rw [flatten_dualList_sl, ← hword] at h2
    have := (h1.append (Coarsens.refl ((stretchContour (((r.sbParts d).J ++ (r.sbParts d).I).filter
      fun f => !f.1)).map fun x => crossWord (r.slProgram d) x.1 x.2))).append h2
    simpa [List.map_append, List.append_assoc, crossWord] using this

/-- **The graft at the hub merges the entries of `A` and of the output list of the box of the leaf.** -/
theorem sl_gh_coarse (hRL : r.graph.R (r.graph.L d) = r.graph.F d) :
    Coarsens ((r.slA d).map (fun it => crossWord (r.slProgram d) (r.slItemFlag it).1 (r.slItemFlag it).2) ++
        (if r.graph.slSide d then
          stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1) ++
            dualList (stretchContour (r.slParts d).I)
        else stretchContour (r.slParts d).I ++
          dualList (stretchContour (((r.slParts d).J ++ (r.slParts d).I).filter fun f => !f.1))).map
          (fun x => crossWord (r.slProgram d) x.1 x.2))
      ((if r.graph.slSide d then (r.slParts d).xg else (r.slParts d).yg).contour.map
        fun x => crossWord (r.slProgram d) x.1 x.2) := by
  have hA : r.slA d = stretchItemsOf ((r.stretches.lookup (r.graph.F d)).getD []) := by
    unfold Record.slA; rw [hRL]
  have e1 : (r.slParts d).J = (r.sbParts d).J := rfl
  have e2 : (r.slParts d).I = (r.sbParts d).I := rfl
  have e3 : (r.slParts d).xg = (r.sbParts d).xg := rfl
  have e4 : (r.slParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1 := rfl
  rw [e1, e2, e3, e4]
  by_cases hs : r.graph.slSide d = true
  · have hI' : (r.sbParts d).I = (r.stretches.lookup (r.graph.F d)).getD [] := by
      show (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = _
      unfold DartCode.sbE₁
      rw [show r.graph.shore.getD d false = true from hs, _root_.if_pos rfl]
    rw [hA, ← hI', sl_stretch_words hI d (fs := (r.sbParts d).I) (r.mem_rtrees_of_lookup _)]
    simp only [hs, ite_true, List.map_append]
    simpa [List.append_assoc] using sl_xg_coarse_entries hI d
  · have hs' : r.graph.slSide d = false := by simpa using hs
    have hJ : (r.sbParts d).J = (r.stretches.lookup (r.graph.F d)).getD [] := by
      show (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = _
      unfold DartCode.sbE₂ DartCode.sbE₁
      rw [show r.graph.shore.getD d false = false from hs', _root_.if_neg (by decide)]
    rw [hA, ← hJ, sl_stretch_words hI d (fs := (r.sbParts d).J) (r.mem_rtrees_of_lookup _)]
    simp only [hs', Bool.false_eq_true, ite_false, List.map_append]
    have h := ygR_coarse_entries (r.slProgram d) r.program (sl_low_word hI d) ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i)
      (r.sbParts d).sL.1 (sl_JI_contour_below hI d) (sl_leftNodes_ok hI d)
    have hsc : stretchContour ((r.sbParts d).J ++ (r.sbParts d).I) =
        stretchContour (r.sbParts d).J ++ stretchContour (r.sbParts d).I := by
      simp [stretchContour, List.flatMap_append]
    rw [hsc, List.map_append] at h
    simpa [List.append_assoc] using h

end Record

end SymPlGH.Paper.Section14Record
