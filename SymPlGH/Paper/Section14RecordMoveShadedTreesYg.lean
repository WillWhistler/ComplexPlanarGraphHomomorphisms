module

public import SymPlGH.Paper.Section14RecordMoveShadedTreesXg

/-!
# The graft at `Q_y` of the shaded bigon against the state (Lemma 14.9, proof of Lemma 14.23)

Under the naming before the normal form, on the program before the normal forms, the graft `ygR` of the record reads
the right names (`YgOK`): the crossing of the `j`-th tree of the left side has the node of the string of that tree
and the chunks of `legs(J) zpy` and of `zLy` at its place, a tree of the right side of `J` keeps its legs and one of
`I` reads its legs renamed to its chunk of `zpy` (`rightOK_append`, `rightOK_suffix`). So it has the structure of the
graft of the state built from the cleaned hanging trees, which cleans like the graft `ygTree` of the state
(`SBGraftIn.yg_merged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Chunks -/

section Chunks

variable {ws ws' : WordProgram} {nm nm' : Naming}

theorem stretchLegs_cons (f : Bool × RTree) (fs : List (Bool × RTree)) :
    stretchLegs ws nm (f :: fs) = (f.2.toCTree ws nm).legs ++ stretchLegs ws nm fs := by
  simp [stretchLegs]

theorem stretchLegs_append (fs gs : List (Bool × RTree)) :
    stretchLegs ws nm (fs ++ gs) = stretchLegs ws nm fs ++ stretchLegs ws nm gs := by
  simp [stretchLegs]

theorem stretchLegs_congr : ∀ fs : List (Bool × RTree), (∀ f ∈ fs, f.2.toCTree ws nm = f.2.toCTree ws' nm) →
    stretchLegs ws nm fs = stretchLegs ws' nm fs
  | [], _ => rfl
  | f :: fs, h => by
    rw [stretchLegs_cons, stretchLegs_cons, h f List.mem_cons_self,
      stretchLegs_congr fs fun g hg => h g (List.mem_cons_of_mem _ hg)]

theorem leftChunk_congr : ∀ (fs : List (Bool × RTree)) (zs : List ℕ) (j : ℕ),
    (∀ f ∈ fs, f.2.toCTree ws nm = f.2.toCTree ws' nm) → leftChunk ws nm fs zs j = leftChunk ws' nm fs zs j
  | [], _, _, _ => rfl
  | f :: fs, zs, j, h => by
    have ih := fun zs j => leftChunk_congr fs zs j fun g hg => h g (List.mem_cons_of_mem _ hg)
    simp only [leftChunk, h f List.mem_cons_self, ih]

theorem leftChunkL_congr : ∀ (fs : List (Bool × RTree)) (zs : List ℕ) (j : ℕ),
    (∀ f ∈ fs, f.2.toCTree ws nm = f.2.toCTree ws' nm) → leftChunkL ws nm fs zs j = leftChunkL ws' nm fs zs j
  | [], _, _, _ => rfl
  | f :: fs, zs, j, h => by
    have ih := fun zs j => leftChunkL_congr fs zs j fun g hg => h g (List.mem_cons_of_mem _ hg)
    simp only [leftChunkL, h f List.mem_cons_self, ih]

theorem leftChunk_length : ∀ (fs : List (Bool × RTree)) (zs : List ℕ) (j : ℕ), j < (leftTrees fs).length →
    (stretchLegs ws nm fs).length ≤ zs.length →
    (leftChunk ws nm fs zs j).length = (((leftTrees fs).getD j (false, .equality .nil)).2.toCTree ws nm).legs.length
  | [], _, _, hj, _ => by simp [leftTrees] at hj
  | f :: fs, zs, j, hj, hz => by
    rw [stretchLegs_cons, List.length_append] at hz
    by_cases hf : f.1 = true
    · have e : leftTrees (f :: fs) = leftTrees fs := by simp [leftTrees, hf]
      rw [e] at hj ⊢
      simp only [leftChunk, hf, ite_true]
      exact leftChunk_length fs _ j hj (by simp only [List.length_drop]; omega)
    · have hf' : f.1 = false := by simpa using hf
      have e : leftTrees (f :: fs) = f :: leftTrees fs := by simp [leftTrees, hf']
      rw [e] at hj ⊢
      simp only [leftChunk, hf', Bool.false_eq_true, ite_false]
      cases j with
      | zero => simp only [ite_true, List.length_take, List.getD_cons_zero]; omega
      | succ j =>
        simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, List.getD_cons_succ]
        exact leftChunk_length fs _ j (by simpa using hj) (by simp only [List.length_drop]; omega)

theorem leftChunkL_length : ∀ (fs : List (Bool × RTree)) (zs : List ℕ) (j : ℕ), j < (leftTrees fs).length →
    (stretchLegs ws nm (leftTrees fs)).length ≤ zs.length →
    (leftChunkL ws nm fs zs j).length = (((leftTrees fs).getD j (false, .equality .nil)).2.toCTree ws nm).legs.length
  | [], _, _, hj, _ => by simp [leftTrees] at hj
  | f :: fs, zs, j, hj, hz => by
    by_cases hf : f.1 = true
    · have e : leftTrees (f :: fs) = leftTrees fs := by simp [leftTrees, hf]
      rw [e] at hj hz ⊢
      simp only [leftChunkL, hf, ite_true]
      exact leftChunkL_length fs _ j hj hz
    · have hf' : f.1 = false := by simpa using hf
      have e : leftTrees (f :: fs) = f :: leftTrees fs := by simp [leftTrees, hf']
      rw [e] at hj hz ⊢
      rw [stretchLegs_cons, List.length_append] at hz
      simp only [leftChunkL, hf', Bool.false_eq_true, ite_false]
      cases j with
      | zero => simp only [ite_true, List.length_take, List.getD_cons_zero]; omega
      | succ j =>
        simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, List.getD_cons_succ]
        exact leftChunkL_length fs _ j (by simpa using hj) (by simp only [List.length_drop]; omega)

/-! ## The trees of the right side -/

/-- **Trees that keep their legs, before trees that read their chunks**: the list of legs of the first trees, then
the chunks. -/
theorem rightOK_append : ∀ (A B : List (Bool × RTree)) (zs : List ℕ),
    (∀ f ∈ A, f.1 = true → f.2.toCTree ws nm' = f.2.toCTree ws nm) → RightOK ws nm nm' B zs →
    RightOK ws nm nm' (A ++ B) (stretchLegs ws nm A ++ zs)
  | [], _, _, _, h => h
  | f :: A, B, zs, hA, hB => by
    rw [stretchLegs_cons, List.cons_append]
    refine ⟨fun hf => ?_, ?_⟩
    · rw [hA f List.mem_cons_self hf, List.append_assoc, List.take_left' rfl]
      exact (CTree.mapLegs_of_fix _ _ fun x _ => renameTo_self_sb _ x).symm
    · rw [List.append_assoc, List.drop_left' rfl]
      exact rightOK_append A B zs (fun g hg => hA g (List.mem_cons_of_mem _ hg)) hB

theorem not_mem_left_of_nodup {A B C : List ℕ} (h : (A ++ B ++ C).Nodup) {x : ℕ} (hx : x ∈ B) : x ∉ A := by
  intro hA
  rw [List.append_assoc, List.nodup_append] at h
  exact h.2.2 x hA x (List.mem_append_left _ hx) rfl

/-- **Trees that read their chunks of `zpy`**, from any place of a list of trees. -/
theorem rightOK_suffix (L : List (Bool × RTree)) (zpy : List ℕ) (hnd : (stretchLegs ws nm L).Nodup)
    (hz : (stretchLegs ws nm L).length ≤ zpy.length)
    (hR : ∀ f ∈ L, f.1 = true →
      f.2.toCTree ws nm' = (f.2.toCTree ws nm).mapLegs (renameTo (stretchLegs ws nm L) zpy)) :
    ∀ (suf pre : List (Bool × RTree)), L = pre ++ suf →
      RightOK ws nm nm' suf (zpy.drop (stretchLegs ws nm pre).length)
  | [], _, _ => trivial
  | f :: suf, pre, hL => by
    have hfL : f ∈ L := by rw [hL]; exact List.mem_append_right _ List.mem_cons_self
    have eL : stretchLegs ws nm L = stretchLegs ws nm pre ++ (f.2.toCTree ws nm).legs ++ stretchLegs ws nm suf := by
      rw [hL, stretchLegs_append, stretchLegs_cons, List.append_assoc]
    have hk : (stretchLegs ws nm pre).length + (f.2.toCTree ws nm).legs.length ≤ zpy.length := by
      rw [eL] at hz; simp only [List.length_append] at hz; omega
    refine ⟨fun hf => ?_, ?_⟩
    · rw [hR f hfL hf]
      refine CTree.mapLegs_congr _ fun x hx => ?_
      have ez : zpy = zpy.take (stretchLegs ws nm pre).length ++
          ((zpy.drop (stretchLegs ws nm pre).length).take (f.2.toCTree ws nm).legs.length ++
            (zpy.drop (stretchLegs ws nm pre).length).drop (f.2.toCTree ws nm).legs.length) := by
        rw [List.take_append_drop, List.take_append_drop]
      have hnd' := hnd
      rw [eL] at hnd'
      conv_lhs => rw [eL, ez, List.append_assoc]
      rw [renameTo_append_left_sb _ _ _ _ (by rw [List.length_take]; omega) (not_mem_left_of_nodup hnd' hx),
        renameTo_append_mem_sb _ _ _ _ (by rw [List.length_take, List.length_drop]; omega) hx]
    · have := rightOK_suffix L zpy hnd hz hR suf (pre ++ [f]) (by rw [hL, List.append_assoc]; rfl)
      rw [stretchLegs_append, List.length_append, ← List.drop_drop] at this
      simpa [stretchLegs] using this

end Chunks

/-! ## Words of the record trees -/

theorem FrMatch.wf_record {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {Fs : List (Bool × CTree)} {fs : List (Bool × RTree)}, FrMatch Kt ws nm Fs fs →
    (∀ f ∈ Fs, f.2.legs.length = (f.2.word (Kt.strand f.1)).length) →
    ∀ g ∈ fs, (g.2.toCTree ws nm).legs.length = ((g.2.toCTree ws nm).word (Kt.strand g.1)).length
  | [], [], .nil, _, g, hg => by simp at hg
  | F :: _, g' :: _, .cons h hr, hw, g, hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [← h.2.1.legs_eq, ← h.1, ← h.2.1.2.1]
      exact hw F List.mem_cons_self
    · exact FrMatch.wf_record hr (fun f hf => hw f (List.mem_cons_of_mem _ hf)) g hg

theorem FrMatch.word_ne {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {Fs : List (Bool × CTree)} {fs : List (Bool × RTree)}, FrMatch Kt ws nm Fs fs →
    (∀ g ∈ fs, (g.2.toCTree ws nm).word (Kt.strand g.1) ≠ []) → ∀ F ∈ Fs, F.2.word (Kt.strand F.1) ≠ []
  | [], [], .nil, _, F, hF => by simp at hF
  | F' :: _, g :: _, .cons h hr, hw, F, hF => by
    rcases List.mem_cons.mp hF with rfl | hF
    · rw [h.2.1.2.1, h.1]; exact hw g List.mem_cons_self
    · exact FrMatch.word_ne hr (fun f hf => hw f (List.mem_cons_of_mem _ hf)) F hF

theorem stripsFull_ygTree_clean (Kt : OpenKit) : ∀ (Fs : List (Bool × CTree)) (zs zLs : List ℕ),
    (∀ F ∈ Fs, F.1 = false → F.2.word (Kt.strand false) ≠ []) → CTree.StripsFull (ygTree Kt (cleanFr Fs) zs zLs)
  | [], _, _, _ => trivial
  | F :: Fs, zs, zLs, h => by
    have ih := stripsFull_ygTree_clean Kt Fs
    simp only [cleanFr] at ih
    rw [show cleanFr (F :: Fs) = (F.1, F.2.clean) :: cleanFr Fs from rfl]
    by_cases hf : F.1 = true
    · simp only [ygTree, hf, ite_true]
      exact ⟨CTree.stripsFull_mapLegs _ _ (CTree.stripsFull_clean_norm _),
        ih _ zLs (fun G hG => h G (List.mem_cons_of_mem _ hG)), trivial⟩
    · have hf' : F.1 = false := by simpa using hf
      simp only [ygTree, hf', Bool.false_eq_true, ite_false, CTree.word_clean]
      refine ⟨fun h₀ => h F List.mem_cons_self hf' (by simpa [WordNode.dualWord] using h₀.1), ?_⟩
      exact ih _ _ fun G hG => h G (List.mem_cons_of_mem _ hG)

/-! ## The graft at `Q_y` -/

variable {Kt : OpenKit} {r : Record} {d : ℕ} {nm : Naming} {zpx zpy zLx zLy : List ℕ} {FJ FI : List (Bool × CTree)}

theorem SBGraftIn.word_toCTree (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) {f : Bool × RTree}
    (hf : f ∈ (r.sbParts d).J ++ (r.sbParts d).I) :
    (f.2.toCTree r.program nm).word (Kt.strand f.1) = itemsString r.program f.2.contour :=
  RTree.word_toCTree _ _ _ f.2 (H.readout f hf)

/-- **The graft at `Q_y` of the record reads the right names.** -/
theorem SBGraftIn.ygOK (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) :
    YgOK Kt (r.sbParts d).sLL.2 nm (sbNaming₀ r d nm zpx zpy zLx zLy) ((r.sbParts d).J ++ (r.sbParts d).I)
      ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i) (r.sbParts d).sL.1
      (stretchLegs r.program nm (r.sbParts d).J ++ zpy) zLy := by
  obtain ⟨more, e₀⟩ := sbProgram_grow₀ r d H.backward H.hang
  have hT : ∀ f ∈ (r.sbParts d).J ++ (r.sbParts d).I,
      f.2.toCTree (r.sbParts d).sLL.2 nm = f.2.toCTree r.program nm := fun f hf => by
    rw [e₀]; exact sb_toCTree_grow r H.backward more nm f.2 (H.hang.below f hf)
  obtain ⟨hlenL, hnodes⟩ := sbLeft_nodes r d H.backward H.hang
  have hlegsI : (stretchLegs r.program nm (r.sbParts d).I).length = zpy.length := by
    rw [H.lzpy, H.frI.legs]
  have hzs : (stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)).length ≤
      (stretchLegs r.program nm (r.sbParts d).J ++ zpy).length := by
    rw [stretchLegs_append, List.length_append, List.length_append, hlegsI]
  have hzL : (stretchLegs r.program nm (leftTrees ((r.sbParts d).J ++ (r.sbParts d).I))).length ≤ zLy.length := by
    rw [H.lzLy, H.fr.lLegs]
  refine ygOK_intro Kt _ nm _ _ _ _ _ _ (fun j hj => ?_) ?_
  · obtain ⟨P, hget, hwP⟩ := hnodes j hj
    have hjL : j < (r.sbParts d).sL.1.length := by rw [hlenL]; exact hj
    set lj := (leftTrees ((r.sbParts d).J ++ (r.sbParts d).I)).getD j (false, .equality .nil) with hlj
    have hmem : lj ∈ leftTrees ((r.sbParts d).J ++ (r.sbParts d).I) := by
      rw [hlj, List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    obtain ⟨hmem₁, hmem₂⟩ := List.mem_filter.mp hmem
    have hl1 : lj.1 = false := by simpa using hmem₂
    have hword : (r.sbParts d).sLL.2.word P = (lj.2.toCTree (r.sbParts d).sLL.2 nm).word (Kt.strand false) := by
      rw [hwP, hT lj hmem₁, ← hl1, H.word_toCTree hmem₁]
    have hlen : ((r.sbParts d).sLL.2.word P).length = (lj.2.toCTree r.program nm).legs.length := by
      rw [hword, hT lj hmem₁, H.fr.wf_record H.wf lj hmem₁, hl1]
    have hkey : ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).getD j 0 =
        2 * r.sbKeyBound + 1 + j := by
      rw [List.getD_eq_getElem _ _ (by simpa using hjL)]
      simp
    refine ⟨P, hget, hword, ?_, ?_⟩
    · rw [hkey, leftChunk_congr _ _ _ hT]
      refine names_of_getD _ _ _ _ _ ?_ fun i => sbNaming₀_y_near r d nm zpx zpy zLx zLy hjL i
      rw [hlen, leftChunk_length _ _ _ hj hzs]
    · rw [hkey, leftChunkL_congr _ _ _ hT]
      refine names_of_getD _ _ _ _ _ ?_ fun i => sbNaming₀_y_far r d nm zpx zpy zLx zLy hjL i
      rw [hlen, List.length_reverse, leftChunkL_length _ _ _ hj hzL]
  · have hJ : stretchLegs (r.sbParts d).sLL.2 nm (r.sbParts d).J = stretchLegs r.program nm (r.sbParts d).J :=
      stretchLegs_congr _ fun f hf => hT f (List.mem_append_left _ hf)
    have hI' : stretchLegs (r.sbParts d).sLL.2 nm (r.sbParts d).I = stretchLegs r.program nm (r.sbParts d).I :=
      stretchLegs_congr _ fun f hf => hT f (List.mem_append_right _ hf)
    rw [← hJ]
    refine rightOK_append _ _ _ (fun f hf hr => ?_) ?_
    · rw [e₀]; exact H.rightJ_toCTree more hf hr
    · have hndI : (stretchLegs (r.sbParts d).sLL.2 nm (r.sbParts d).I).Nodup := by
        rw [hI']
        have := H.nodup
        rw [stretchLegs_append] at this
        exact (List.nodup_append.mp this).2.1
      have h0 := rightOK_suffix (nm' := sbNaming₀ r d nm zpx zpy zLx zLy) (r.sbParts d).I zpy hndI
        (by rw [hI', hlegsI]) (fun f hf hr => ?_) (r.sbParts d).I [] rfl
      · simpa [stretchLegs] using h0
      · have hf' : f ∈ (r.sbParts d).J ++ (r.sbParts d).I := List.mem_append_right _ hf
        rw [hT f hf', hI', e₀, sb_toCTree_low r d nm zpx zpy zLx zLy H.backward more f.2 (H.hang.below f hf')
          (H.keys f hf')]
        refine CTree.mapLegs_congr _ fun x hx => ?_
        have h₁ : x ∉ stretchLegs r.program nm (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1) := by
          unfold stretchLegs
          intro hm
          obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.mp hm
          obtain ⟨hg₁, hg₂⟩ := List.mem_filter.mp hg
          exact H.disjoint hf' hg₁ (by simp at hg₂; rw [hr, hg₂]; decide) hx hxg
        simp only [sbσ, sbRename, h₁, ite_false]

/-- **The graft at `Q_y` of the record has the structure of a graft that cleans like the graft of the state.** -/
theorem SBGraftIn.yg_merged (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) :
    ∃ Sy : CTree, CTree.Merged ((r.sbParts d).yg.toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy)) Sy ∧
      Sy.clean = (ygTree Kt (FJ ++ FI) (intervalLegs FJ ++ zpy) zLy).clean ∧ CTree.StripsFull Sy := by
  obtain ⟨more, e₀⟩ := sbProgram_grow₀ r d H.backward H.hang
  refine ⟨ygTree Kt (cleanFr (FJ ++ FI)) (intervalLegs FJ ++ zpy) zLy, ?_, (clean_ygTree Kt _ _ _).symm, ?_⟩
  · rw [sbParts_yg, toCTree_ygR Kt _ nm _ _ _ _ _ _ H.ygOK, e₀, H.grow_stretchC more, H.frJ.legs]
    refine merged_ygTree H.fr H.wf _ _ ?_ ?_
    · rw [show intervalLegs (FJ ++ FI) = intervalLegs FJ ++ intervalLegs FI by simp [intervalLegs], H.frJ.legs,
        List.length_append, List.length_append, H.lzpy]
    · rw [H.lzLy]
  · refine stripsFull_ygTree_clean Kt _ _ _ fun F hF hl => ?_
    have := H.fr.word_ne (fun g hg => by
      rw [H.word_toCTree hg]
      exact itemsString_ne_nil H.wordsNonempty (H.hang.contour g hg) (H.hang.contour_below g hg)) F hF
    rwa [hl] at this

end SymPlGH.Paper.Section14Record
