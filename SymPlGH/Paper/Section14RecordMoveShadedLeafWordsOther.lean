module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsMerged
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOtherEntries
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvKeys
public import SymPlGH.Paper.Section14RecordMoveShadedCoarseRuns
public import SymPlGH.Paper.Section14RecordMoveShadedLetters

/-!
# The strings of the faces other than `W` through the shaded doubled leaf (proof of Lemma 14.23, `Boxes`)

Away from the final digon, the trees of the record that the move keeps and the new tree of the hub are trees of the
record after the move (`Record.sl_kept_vertex_mem`, `Record.sl_hub_mem`, `Record.sl_kept_stretch_mem`), and an item
of such a tree reads after the move the string its tree gives it (`Record.itemWord_of_tree`). An item that the move
leaves alone reads the same string after the move; a run of the hub's tree away from the graft corner merges its
strings to those of what the normal form of the hub makes of it (`Record.sl_hub_run_coarse`). So every entry of a face
other than `W` merges its strings to those of its entry after the move (`sl_entry_coarse`), and so does the
whole reading (`sl_other_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

/-- **The string of an item of a tree of a record whose trees have distinct keys** is the string its tree gives
it. -/
theorem itemWord_of_tree {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {t : RTree} (ht : t ∈ s.rtrees)
    {it : RItem} (hk : it.key ∈ t.keys) : s.itemWord it = wordOf s.program ((t.invOf it.key).getD false) it := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  rw [Record.itemWord_eq, reduceOption_headD_of_unique false _ i (by simpa using hi)]
  · simp
  · intro j hj hne
    simp only [List.getElem_map]
    exact RTree.invOf_none _ (flatMap_nodup_disjoint hnd hi (by simpa using hj) (Ne.symm hne) hk)

/-- **A run of a tree with a graft, between corners other than the graft corner, merges its strings to those of what
the normal form makes of it**, when the legs of the items read the strings by letters before and after the normal
form. -/
theorem graft_run_coarse (Kt : OpenKit) {ltr : ℕ → Letter} (kP : ℕ) (g T₀ : RTree) (hl : T₀.Live)
    (hnd₀ : T₀.keys.Nodup) {c₁ c₂ : Option ℕ} {G : List RItem} (hD : Delim c₁ c₂ G T₀.citems)
    (h₁ : c₁ ≠ some kP) (h₂ : c₂ ≠ some kP) (hg : ∀ it ∈ G, it.key ∉ g.keys) (s : WordProgram × ℕ)
    (hB : Backward s.1) (hb : (RTree.sbSubstCorner kP g T₀).NodesBelow s.1.length)
    (hk : ∀ κ ∈ (RTree.sbSubstCorner kP g T₀).keys, κ < s.2) (hf : (RTree.sbSubstCorner kP g T₀).ReadoutsFit s.1)
    (hnd : (RTree.sbSubstCorner kP g T₀).keys.Nodup) (nm : Naming) {V W : RItem → Word}
    (hV : ∀ it ∈ G, (it.legs s.1 nm).map ltr = V it)
    (hW : ∀ it, Sum.inl it ∈ ((RTree.sbSubstCorner kP g T₀).norm s).1.citems →
      (it.legs ((RTree.sbSubstCorner kP g T₀).norm s).2.1.1
        (normNaming ((RTree.sbSubstCorner kP g T₀).norm s).2.2 nm)).map ltr = W it) :
    Coarsens (G.map V) ((NormStep.applyAll ((RTree.sbSubstCorner kP g T₀).norm s).2.2 G).map W) := by
  have hD' : Delim c₁ c₂ G (RTree.sbSubstCorner kP g T₀).citems := by
    rw [RTree.citems_sbSubstCorner]
    exact hD.subst kP g.citems h₁ h₂
  obtain ⟨hIC, hmem⟩ := RTree.norm_run_kept Kt _ s hB hb hk hf hnd nm hD'
  have hfil : G.filter (fun it => decide (it.key ∉ (RTree.sbSubstCorner kP g T₀).deadCross.map Prod.fst)) = G := by
    refine List.filter_eq_self.mpr fun it hit => ?_
    simp only [decide_eq_true_eq]
    intro hm
    obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hm
    rcases RTree.dead_loc kP g T₀ hl hnd₀ x hx with h | h
    · exact hg it hit (hxk ▸ h)
    · exact run_avoids_dead h hD h₁ h₂ it hit hxk.symm
  rw [hfil] at hIC
  obtain ⟨bs, e₁, e₂, hbs⟩ := hIC
  exact coarsens_of_icoarse bs G _ e₁ e₂ hbs hV fun it hit => hW it (hmem it hit)

/-! ## Letters for the legs of the hub's tree -/

/-- **The legs of a tree whose crossings have the passages of the merged reading read, by the letters of the merged
reading on the program of the normal forms, the strings of its items**, on any program the program of the normal
forms extends. -/
theorem sl_pre_letters {r : Record} {d : ℕ} {T : RTree} {ws₀ : WordProgram}
    (hw : ∃ m, r.slProgram d = ws₀ ++ m) (hp : T.PassBy r.sbInv) (hnd : T.keys.Nodup)
    (hb : T.NodesBelow ws₀.length) :
    T.Letters (wordLetters (keyWords (r.slProgram d) r.sbInv T.ritems)) ws₀ pairNaming := by
  obtain ⟨m, hm⟩ := hw
  exact RTree.letters_of_wordsBy _ (RTree.wordsBy_keyWords hm _ hp
    (fun it hit => nodeOfKey_eq (RTree.ritems_node_unique T hnd) hit) hb)

/-- **The legs of an item of such a tree read its string in the merged reading.** -/
theorem sl_pre_legs {r : Record} {d : ℕ} {T : RTree} (hnd : T.keys.Nodup) {it : RItem} (hit : it ∈ T.ritems)
    {ws₀ : WordProgram} (hw : ∃ m, r.slProgram d = ws₀ ++ m) (hn : it.node < ws₀.length) :
    (it.legs ws₀ pairNaming).map (wordLetters (keyWords (r.slProgram d) r.sbInv T.ritems)) = r.slVf d it := by
  have hno := nodeOfKey_eq (RTree.ritems_node_unique T hnd) hit
  have e : keyWords (r.slProgram d) r.sbInv T.ritems it.key it.sideCode = r.slVf d it := by
    show itemWordBy (r.slProgram d) r.sbInv ⟨it.key, sideOfCode it.sideCode, nodeOfKey T.ritems it.key⟩ =
      itemWordBy (r.slProgram d) r.sbInv it
    rw [sideOfCode_sideCode, hno]
  obtain ⟨m, hm⟩ := hw
  unfold RItem.legs
  rw [names_wordLetters _ _ _ _ (by rw [e, Record.slVf, itemWordBy_length, hm, WordProgram.word_append _ _ hn]), e]

/-- **The legs of an item of a tree of a record read its string**, when the tree's legs read the strings of its
items. -/
theorem post_legs {ltr : ℕ → Letter} {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {t : RTree}
    (ht : t ∈ s.rtrees) {ws : WordProgram} {nm : Naming} (hlet : t.Letters ltr ws nm) (hb : t.NodesBelow ws.length)
    (hw : ∃ m, s.program = ws ++ m) {it : RItem} (hit : it ∈ t.ritems) :
    (it.legs ws nm).map ltr = s.itemWord it := by
  have hndt : t.keys.Nodup := (List.nodup_flatMap.mp hnd).1 t ht
  obtain ⟨hk, hn⟩ := RTree.mem_ritems t hb it hit
  rw [RTree.ritems_letters ltr t hndt hlet it hit, itemWord_of_tree hnd ht hk]
  obtain ⟨m, hm⟩ := hw
  rw [hm, wordOf_append _ hn]

section After

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
  (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}

/-- A vertex tree of neither end of the bigon is a tree of the record after the move. -/
theorem sl_kept_vertex_mem (h : shadedLeafOpAt ops test scale r d = some r')
    (hfin : r.graph.slFinal d = false) {k₀ : ℕ} (hk₀ : k₀ < r.vertexTrees.length)
    (hx : k₀ ≠ (r.sbParts d).ix) (hy : k₀ ≠ (r.sbParts d).iy) : r.vertexTrees[k₀].2 ∈ r'.rtrees := by
  obtain ⟨-, -, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨hf, -⟩ | ⟨-, hvt, -⟩
  · rw [hfin] at hf; cases hf
  refine List.mem_append_left _ (List.mem_map.mpr ⟨(rankBelow (ubKeep r.graph d) r.vertexTrees[k₀].1,
    r.vertexTrees[k₀].2), ?_, rfl⟩)
  rw [hvt]
  refine List.mem_map.mpr ⟨r.vertexTrees[k₀], ?_, rfl⟩
  set ih := if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy
  set iu := if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix
  have hih : k₀ ≠ ih := by simp only [ih]; split <;> assumption
  have hiu : k₀ ≠ iu := by simp only [iu]; split <;> assumption
  have hlen : k₀ < (r.vertexTrees.set ih ((if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.1,
      r.slHubTree d)).length := by simpa using hk₀
  have := List.mem_eraseIdx_iff_getElem.mpr ⟨k₀, hlen, hiu, rfl⟩
  rwa [List.getElem_set_ne (Ne.symm hih)] at this

/-- The new tree of the hub is a tree of the record after the move. -/
theorem sl_hub_mem (hS : SLShape r d) (h : shadedLeafOpAt ops test scale r d = some r')
    (hfin : r.graph.slFinal d = false) : r.slHubTree d ∈ r'.rtrees := by
  obtain ⟨-, -, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨hf, -⟩ | ⟨-, hvt, -⟩
  · rw [hfin] at hf; cases hf
  set ih := if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy
  set iu := if r.graph.slSide d then (r.sbParts d).iy else (r.sbParts d).ix
  set v := ((if r.graph.slSide d then (r.sbParts d).vx else (r.sbParts d).vy).1.1, r.slHubTree d)
  have hne : ih ≠ iu := by simp only [ih, iu]; split <;> [exact hS.ix_ne; exact Ne.symm hS.ix_ne]
  have hlt : ih < r.vertexTrees.length := by simp only [ih]; split <;> [exact hS.ix_lt; exact hS.iy_lt]
  have hlen : ih < (r.vertexTrees.set ih v).length := by simpa using hlt
  have hm := List.mem_eraseIdx_iff_getElem.mpr ⟨ih, hlen, hne, rfl⟩
  rw [List.getElem_set_self] at hm
  refine List.mem_append_left _ (List.mem_map.mpr ⟨(rankBelow (ubKeep r.graph d) v.1, v.2), ?_, rfl⟩)
  rw [hvt]
  exact List.mem_map.mpr ⟨v, hm, rfl⟩

/-- A tree of a stretch on an edge that the move keeps is a tree of the record after the move. -/
theorem sl_kept_stretch_mem (h : shadedLeafOpAt ops test scale r d = some r') (hfin : r.graph.slFinal d = false)
    {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) (hk : ubKeep r.graph d s.1 = true)
    {g : Bool × RTree} (hg : g ∈ s.2) : g.2 ∈ r'.rtrees := by
  obtain ⟨-, -, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨hf, -⟩ | ⟨-, -, hst⟩
  · rw [hfin] at hf; cases hf
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(rankBelow (ubKeep r.graph d) s.1, s.2), ?_,
    List.mem_map.mpr ⟨g, hg, rfl⟩⟩)
  rw [hst]
  exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, hk⟩, rfl⟩


omit ops test scale in
/-- **The removed crossings of the hub are removed crossings of the hub's tree before its normal form.** -/
theorem sl_stubsH_dead {κ : ℕ} (hκ : κ ∈ (r.slStubsH d).map Prod.fst) :
    κ ∈ (if r.graph.slSide d then r.slTx d else r.slTy d).deadCross.map Prod.fst := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hκ
  obtain ⟨hx₁, hx₂⟩ := List.mem_filter.mp hx
  simp only [decide_eq_true_eq] at hx₂
  rw [Record.slStubs, ← Record.slStubs, sl_stubs_eq] at hx₁
  rcases List.mem_append.mp hx₁ with h' | h'
  · cases hs : r.graph.slSide d
    · exact absurd (RTree.mem_deadCross_keys (List.mem_map_of_mem h')) (by rw [← Record.slTu₀_side_false r d hs]; exact hx₂)
    · simp only [ite_true]; exact List.mem_map_of_mem h'
  · cases hs : r.graph.slSide d
    · simp only [Bool.false_eq_true, ite_false]; exact List.mem_map_of_mem h'
    · exact absurd (RTree.mem_deadCross_keys (List.mem_map_of_mem h')) (by rw [← Record.slTu₀_side_true r d hs]; exact hx₂)

omit ops test scale in
/-- A key that no step of the normal forms touches is the key of no removed crossing of the hub. -/
theorem sl_not_stubH {κ : ℕ} (h : ∀ x ∈ (r.slParts d).steps, κ ∉ x.touched) : κ ∉ (r.slStubsH d).map Prod.fst := by
  intro hκ
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hκ
  obtain ⟨y, hy, hy'⟩ := NormStep.stubs_touched (steps := (r.slParts d).steps)
    (List.mem_map_of_mem (List.mem_filter.mp hx).1)
  exact h y hy hy'

/-- **A run of the hub's re-rooted tree between corners other than the graft corner merges its strings in the
merged reading to the strings after the move of what the steps of the move make of it.** -/
theorem sl_hub_run_coarse (hI : RunInv K r) (hS : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hfin : r.graph.slFinal d = false) (h : shadedLeafOpAt ops test scale r d = some r') {Grr : List RItem}
    {c₁ c₂ : Option ℕ}
    (hG : Delim c₁ c₂ Grr (if r.graph.slSide d then (r.sbParts d).vx.1.2 else (r.sbParts d).vy.1.2).citems)
    (h₁ : c₁ ≠ some (if r.graph.slSide d then r.graph.sbCname (r.graph.sbP d) else r.graph.sbCname (r.graph.sbQ d)))
    (h₂ : c₂ ≠ some (if r.graph.slSide d then r.graph.sbCname (r.graph.sbP d) else r.graph.sbCname (r.graph.sbQ d)))
    (hlive : (if r.graph.slSide d then (r.sbParts d).vx.1.2 else (r.sbParts d).vy.1.2).Live)
    (hnode : ∀ it ∈ Grr, it.node < r.program.length) :
    Coarsens (Grr.map (r.slVf d)) ((NormStep.applyAll (r.slParts d).steps Grr).map r'.itemWord) ∧
      (∀ it ∈ Grr, it.key ∉ (r.slStubsH d).map Prod.fst) ∧
      ∀ it ∈ NormStep.applyAll (r.slParts d).steps Grr, it.key ∉ (r.slStubsH d).map Prod.fst := by
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hx := Record.sl_pre_x hI d
  have hy := Record.sl_pre_y hI d
  have hok := Record.sl_norm_x hI d shadedKit₀ false
  have hoky := Record.sl_norm_y hI d shadedKit₀ false
  have hsteps : (r.slParts d).steps = (r.slParts d).nx.2.2 ++ (r.slParts d).ny.2.2 := rfl
  have hnd' := shadedLeafOp_keysNodup ops test scale hI hS hcnt h
  have hhub := sl_hub_mem ops test scale hS h hfin
  obtain ⟨mR, hmR⟩ := (shadedLeafOp_some ops test scale h).2.2.2.1
  obtain ⟨my, hmy⟩ := hoky.grow
  obtain ⟨mx, hmx⟩ := hok.grow
  obtain ⟨mL, hmL⟩ := (Record.sb_sLL_spec hI d).1
  have hprog : r.slProgram d = (r.slParts d).ny.2.1.1 := rfl
  rw [hsteps, applyAll_append]
  cases hs : r.graph.slSide d
  · -- the hub is `y`
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hG h₁ h₂ hlive
    have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hfin]; rfl
    have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
    have hYn0 : (r.slTy d).keys.Nodup := by rw [hty]; exact (sl_pre_y_keys hI hS (hcnt.2 hcy)).1
    obtain ⟨hT₀n, hT₀g⟩ := keys_of_subst_sl (by rw [← hty]; exact hYn0) (hcnt.2 hcy)
    have hGk : ∀ it ∈ Grr, it.key ∈ (r.slTy d).keys := fun it hit => by
      rw [hty]; exact keys_mem_subst_sl (RTree.citems_key _ it (Delim.mem_runs hG |> fun h => mem_of_mem_runs h hit))
    have tX := RTree.norm_touched' (r.slTx d) ((r.sbParts d).sLL.2, F₀)
    rw [← Record.slParts_nx] at tX
    rw [applyAll_untouched (r.slParts d).nx.2.2 Grr fun x hx' it hit hm' => by
      rcases tX x hx' _ hm' with h' | h'
      · exact sl_XY_disj hI hS h' (hGk it hit)
      · have := sl_ty_lt hI hS (hGk it hit); omega]
    have hy' := hy
    have hYn := hYn0
    rw [hty] at hy' hYn
    have hny : (r.slParts d).ny = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2).norm (r.slParts d).nx.2.1 := by rw [Record.slParts_ny, hty]
    have hD' : Delim c₁ c₂ Grr (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2).citems := by
      rw [RTree.citems_sbSubstCorner]; exact hG.subst _ _ h₁ h₂
    have hlet := sl_pre_letters (r := r) (d := d) ⟨my, by rw [hprog, hmy]⟩ (sb_y_passBy hI d) hYn hy'.1
    have spec := RTree.norm_spec shadedKit₀ false _ (r.slParts d).nx.2.1 hok.backward hy'.1 hy'.2.1 hy'.2.2
    have hlet' := RTree.norm_letters _ shadedKit₀ _ _ hok.backward hy'.1 hy'.2.1 hy'.2.2 pairNaming hlet
    have hdead : ∀ κ ∈ (r.slStubsH d).map Prod.fst, κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d))
        (r.sbParts d).yg (r.sbParts d).vy.1.2).deadCross.map Prod.fst := by
      intro κ hκ; have := sl_stubsH_dead hκ; simp only [hs, Bool.false_eq_true, ite_false, hty] at this; exact this
    have pre : ∀ it ∈ Grr, it.key ∉ (r.slStubsH d).map Prod.fst := by
      intro it hit hκ
      obtain ⟨x, hx, hxk⟩ := List.mem_map.mp (hdead _ hκ)
      rcases RTree.dead_loc _ _ _ hlive hT₀n x hx with h' | h'
      · exact hT₀g _ (RTree.citems_key _ it (mem_of_mem_runs (Delim.mem_runs hG) hit)) (hxk ▸ h')
      · exact run_avoids_dead h' hG h₁ h₂ it hit hxk.symm
    obtain ⟨-, hmemN⟩ := RTree.norm_run_kept shadedKit₀ _ (r.slParts d).nx.2.1 hok.backward hy'.1 hy'.2.1 hy'.2.2
      hYn pairNaming hD'
    rw [← hny] at hmemN
    have post : ∀ it ∈ NormStep.applyAll (r.slParts d).ny.2.2 Grr, it.key ∉ (r.slStubsH d).map Prod.fst := by
      intro it hit hκ
      have hd₀ := hdead _ hκ
      have hk₀ := hy'.2.1 _ (RTree.mem_deadCross_keys hd₀)
      have hkn : it.key ∈ (r.slParts d).ny.1.keys :=
        RTree.key_mem_keys_of_ritems _ it (mem_ritems_of_citems (hmemN it hit))
      rw [hny] at hkn
      rcases RTree.norm_keys_live _ _ hYn _ hkn with h' | h'
      · exact h' hd₀
      · omega
    refine ⟨?_, pre, post⟩
    rw [hny]
    refine graft_run_coarse shadedKit₀ _ _ _ hlive hT₀n hG h₁ h₂ (fun it hit => hT₀g _ (RTree.citems_key _ it
      (mem_of_mem_runs (Delim.mem_runs hG) hit))) _ hok.backward hy'.1 hy'.2.1 hy'.2.2 hYn pairNaming
      (fun it hit => sl_pre_legs hYn (mem_ritems_of_delim hD' it hit) ⟨my, by rw [hprog, hmy]⟩ ?_)
      (fun it hit => post_legs hnd' (t := (r.slParts d).ny.1) ?_ (by rw [hny]; exact hlet') (by rw [hny]; exact spec.2.1)
        ⟨mR, by rw [hmR, hprog, hny]⟩ (by rw [hny]; exact mem_ritems_of_citems hit))
    · have := hnode it hit
      rw [hmx]; show it.node < ((r.sbParts d).sLL.2 ++ mx).length
      rw [hmL]; simp; omega
    · have e : r.slHubTree d = (r.slParts d).ny.1 := by unfold Record.slHubTree; rw [hs]; rfl
      rw [← e]; exact hhub
  · -- the hub is `x`
    simp only [hs, ↓reduceIte] at hG h₁ h₂ hlive
    have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hfin]; rfl
    have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
    have hXn : (r.slTx d).keys.Nodup := by rw [htx]; exact (sl_pre_x_keys hI hS (hcnt.1 hcx)).1
    have hx' := hx
    rw [htx] at hx' hXn
    obtain ⟨hT₀n, hT₀g⟩ := keys_of_subst_sl hXn (hcnt.1 hcx)
    have hnx : (r.slParts d).nx = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2).norm ((r.sbParts d).sLL.2, F₀) := by rw [Record.slParts_nx, htx]
    have spec := RTree.norm_spec shadedKit₀ false _ ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1
      hx'.1 hx'.2.1 hx'.2.2
    rw [← hnx] at spec
    have kA := (RTree.norm_keys_sub (r.slTx d) ((r.sbParts d).sLL.2, F₀)).1
    rw [← Record.slParts_nx] at kA
    have hD' : Delim c₁ c₂ Grr (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2).citems := by
      rw [RTree.citems_sbSubstCorner]; exact hG.subst _ _ h₁ h₂
    obtain ⟨-, hmem⟩ := RTree.norm_run_kept shadedKit₀ _ ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1
      hx'.1 hx'.2.1 hx'.2.2 hXn pairNaming hD'
    rw [← hnx] at hmem
    have hG'm : ∀ it ∈ NormStep.applyAll (r.slParts d).nx.2.2 Grr, it ∈ (r.slParts d).nx.1.ritems :=
      fun it hit => mem_ritems_of_citems (hmem it hit)
    have hG'k : ∀ it ∈ NormStep.applyAll (r.slParts d).nx.2.2 Grr, it.key < (r.slParts d).nx.2.1.2 :=
      fun it hit => spec.2.2.1 _ (RTree.key_mem_keys_of_ritems _ it (hG'm it hit))
    have tY := RTree.norm_touched' (r.slTy d) (r.slParts d).nx.2.1
    rw [← Record.slParts_ny] at tY
    rw [applyAll_untouched (r.slParts d).ny.2.2 _ fun x hx'' it hit hm' => by
      have hk := RTree.key_mem_keys_of_ritems _ it (hG'm it hit)
      rcases tY x hx'' _ hm' with h' | h' <;> rcases kA _ hk with h'' | h''
      · exact sl_XY_disj hI hS h'' h'
      · have := sl_ty_lt hI hS h'; omega
      · have := hG'k it hit; omega
      · have := hG'k it hit; omega]
    have hwx : ∃ m, r.slProgram d = (r.sbParts d).sLL.2 ++ m := ⟨mx ++ my, by
      rw [hprog, hmy, hmx]; simp⟩
    have hlet := sl_pre_letters (r := r) (d := d) hwx (sb_x_passBy hI d) hXn hx'.1
    have hlet' := RTree.norm_letters _ shadedKit₀ _ ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1
      hx'.1 hx'.2.1 hx'.2.2 pairNaming hlet
    rw [← hnx] at hlet'
    have e : r.slHubTree d = (r.slParts d).nx.1 := by unfold Record.slHubTree; rw [hs]; rfl
    have hhub' : (r.slParts d).nx.1 ∈ r'.rtrees := e ▸ hhub
    have hwR : ∃ m, r'.program = (r.slParts d).nx.2.1.1 ++ m := ⟨my ++ mR, by rw [hmR, hprog, hmy, List.append_assoc]⟩
    have hW : ∀ it, Sum.inl it ∈ (r.slParts d).nx.1.citems →
        (it.legs (r.slParts d).nx.2.1.1 (normNaming (r.slParts d).nx.2.2 pairNaming)).map
          (wordLetters (keyWords (r.slProgram d) r.sbInv (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d))
            (r.sbParts d).xg (r.sbParts d).vx.1.2).ritems)) = r'.itemWord it :=
      fun it hit => post_legs hnd' hhub' hlet' spec.2.1 hwR (mem_ritems_of_citems hit)
    have hV : ∀ it ∈ Grr, (it.legs (r.sbParts d).sLL.2 pairNaming).map
        (wordLetters (keyWords (r.slProgram d) r.sbInv (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d))
          (r.sbParts d).xg (r.sbParts d).vx.1.2).ritems)) = r.slVf d it := by
      intro it hit
      refine sl_pre_legs hXn (mem_ritems_of_delim hD' it hit) hwx ?_
      have := hnode it hit
      rw [hmL]; simp; omega
    have key := graft_run_coarse shadedKit₀ _ _ _ hlive hT₀n hG h₁ h₂ (fun it hit => hT₀g _ (RTree.citems_key _ it
      (mem_of_mem_runs (Delim.mem_runs hG) hit))) ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1 hx'.1
      hx'.2.1 hx'.2.2 hXn pairNaming hV (by rw [← hnx]; exact hW)
    rw [← hnx] at key
    have hdead : ∀ κ ∈ (r.slStubsH d).map Prod.fst, κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d))
        (r.sbParts d).xg (r.sbParts d).vx.1.2).deadCross.map Prod.fst := by
      intro κ hκ; have := sl_stubsH_dead hκ; simp only [hs, ite_true, htx] at this; exact this
    have pre : ∀ it ∈ Grr, it.key ∉ (r.slStubsH d).map Prod.fst := by
      intro it hit hκ
      obtain ⟨x, hx, hxk⟩ := List.mem_map.mp (hdead _ hκ)
      rcases RTree.dead_loc _ _ _ hlive hT₀n x hx with h' | h'
      · exact hT₀g _ (RTree.citems_key _ it (mem_of_mem_runs (Delim.mem_runs hG) hit)) (hxk ▸ h')
      · exact run_avoids_dead h' hG h₁ h₂ it hit hxk.symm
    have post : ∀ it ∈ NormStep.applyAll (r.slParts d).nx.2.2 Grr, it.key ∉ (r.slStubsH d).map Prod.fst := by
      intro it hit hκ
      have hd₀ := hdead _ hκ
      have hk₀ := hx'.2.1 _ (RTree.mem_deadCross_keys hd₀)
      have hkn : it.key ∈ (r.slParts d).nx.1.keys := RTree.key_mem_keys_of_ritems _ it (hG'm it hit)
      rw [hnx] at hkn
      rcases RTree.norm_keys_live _ _ hXn _ hkn with h' | h'
      · exact h' hd₀
      · simp at h'; omega
    exact ⟨key, pre, post⟩

end After

end Record

/-- **An item of a tree of both records reads the same string after the move.** -/
theorem sl_kept_word {r r' : Record} (hnd : (r.rtrees.flatMap RTree.keys).Nodup)
    (hnd' : (r'.rtrees.flatMap RTree.keys).Nodup) {t : RTree} (ht : t ∈ r.rtrees) (ht' : t ∈ r'.rtrees) {it : RItem}
    (hk : it.key ∈ t.keys) (hp : ∃ m, r'.program = r.program ++ m) (hn : it.node < r.program.length) :
    r'.itemWord it = r.itemWord it := by
  rw [Record.itemWord_of_tree hnd' ht' hk, Record.itemWord_of_tree hnd ht hk]
  obtain ⟨m, hm⟩ := hp
  rw [hm, wordOf_append _ hn]

section Entries

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- **A white corner at a dart other than `R d`, `L d` and the dart after `L d`**: it is no corner of the leaf, and
neither its black neighbours in the record of its vertex nor the root next to it is the hub's black corner in the
bigon. -/
theorem sl_corner_avoid (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) {d : ℕ}
    (ha : Applies r .shadedLeaf d) {y : Dt} (hy : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcol : st.C.faceColour y = true) (hyd : (e y).val = d) {u : VRec Dt} (hu' : u ∈ st.verts) {A B : List Dt} {c : Dt}
    (hAB : u.ds = A ++ c :: B) (hcw : st.black c = false) (h₁ : (e (st.S.left c)).val ≠ r.graph.R d)
    (h₂ : (e (st.S.left c)).val ≠ r.graph.L d) (h₃ : (e (st.S.left c)).val ≠ r.graph.F (r.graph.L d)) :
    y ∉ u.root :: u.ds ∧ (∀ a, A.getLast? = some a → a ≠ st.S.right y) ∧ (A = [] → u.root ≠ st.S.right y) ∧
      (∀ b, B.head? = some b → b ≠ st.S.right y) ∧ (B = [] → u.root ≠ st.S.right y) := by
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  have hcyc : IsCycleList st.S.left⁻¹ (u.root :: u.ds) := hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
  rw [hAB] at hcyc
  have hLR := ha.2.2.2.1
  have hA : st.S.left c = st.S.right y → False := fun h => by
    apply h₁; rw [h, eR, hyd]
  have hB : c = st.S.left (st.S.right y) → False := fun h => by
    apply h₃
    rw [h, eL, eL, eR, hyd]
    show r.graph.L (r.graph.L (r.graph.R d)) = r.graph.L (r.graph.R (r.graph.L d))
    rw [← hLR]
  refine ⟨fun hyu => ?_, fun a ha' e₁ => ?_, fun hA0 e₁ => ?_, fun b hb e₁ => ?_, fun hB0 e₁ => ?_⟩
  · have hLL : st.S.left (st.S.left y) = y := hy.1.second_to_first
    have hcu : c ∈ u.root :: u.ds := by rw [hAB]; simp
    have hcyc' : IsCycleList st.S.left⁻¹ (u.root :: u.ds) := hu.records.vertCycle (u.root, u.ds)
      (List.mem_map_of_mem hu')
    have hs := Equiv.Perm.sameCycle_inv.mp (hcyc'.sameCycle_of_mem hyu hcu)
    rcases sameCycle_two_sl hLL hs with rfl | rfl
    · apply h₂; rw [eL, hyd]
    · have hb : st.black (st.S.left y) = true := by
        show st.C.faceColour (st.S.left (st.S.left y)) = true
        rw [hLL]; exact hcol
      rw [hb] at hcw; cases hcw
  · obtain ⟨A₀, rfl⟩ : ∃ A₀, A = A₀ ++ [a] := by
      rcases List.eq_nil_or_concat A with rfl | ⟨A₀, a', rfl⟩
      · simp at ha'
      · obtain rfl : a' = a := by simpa using ha'
        exact ⟨A₀, List.concat_eq_append⟩
    have h := cycle_step_sl (X := u.root :: A₀) (a := a) (b := c) (Y := B) (by simpa using hcyc)
    apply hA
    rw [← h, ← e₁]; simp
  · subst hA0
    have h := cycle_step_sl (X := []) (a := u.root) (b := c) (Y := B) (by simpa using hcyc)
    apply hA
    rw [← h, ← e₁]; simp
  · obtain ⟨B₀, rfl⟩ : ∃ B₀, B = b :: B₀ := by
      cases B with
      | nil => simp at hb
      | cons b' B₀ =>
        obtain rfl : b' = b := by simpa using hb
        exact ⟨B₀, rfl⟩
    have h := cycle_step_sl (X := u.root :: A) (a := c) (b := b) (Y := B₀) (by simpa using hcyc)
    apply hB
    rw [← e₁, ← h]; simp
  · subst hB0
    have h := cycle_wrap_sl (a := u.root) (Y := A) (z := c) (by simpa using hcyc)
    apply hB
    rw [← e₁, ← h]; simp

theorem triple_append_sl {a b c e : List Word} {X Y X' Y' : List RItem} {P : RItem → Prop}
    (h₁ : Coarsens a b ∧ (∀ it ∈ X, P it) ∧ ∀ it ∈ X', P it) (h₂ : Coarsens c e ∧ (∀ it ∈ Y, P it) ∧ ∀ it ∈ Y', P it) :
    Coarsens (a ++ c) (b ++ e) ∧ (∀ it ∈ X ++ Y, P it) ∧ ∀ it ∈ X' ++ Y', P it :=
  ⟨h₁.1.append h₂.1, fun it hit => (List.mem_append.mp hit).elim (h₁.2.1 it) (h₂.2.1 it),
    fun it hit => (List.mem_append.mp hit).elim (h₁.2.2 it) (h₂.2.2 it)⟩

/-- **An entry of a face at a dart other than `R d`, `L d` and the dart after `L d`, re-keyed and carried through the
steps of the normal forms, merges its strings to those after the move**; neither it nor what the steps make of it
holds a side of a removed crossing of the hub. -/
theorem sl_entry_coarse {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    {r' : Record} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (hop : shadedLeafOpAt ops test scale r d = some r') {j : ℕ}
    (hj : j < r.faces.length) {k : ℕ} (hk : k < (r.faces[j]).2.1.length)
    (hW₀ : ∀ hk' : k < (r.faces[j]).1.length, (r.faces[j]).1[k] ≠ r.graph.R d ∧ (r.faces[j]).1[k] ≠ r.graph.L d ∧
      (r.faces[j]).1[k] ≠ r.graph.F (r.graph.L d)) :
    Coarsens (((r.faces[j]).2.1[k]).map r.itemWord)
      ((NormStep.applyAll (r.slParts d).steps (((r.faces[j]).2.1[k]).map (r.slRR d))).map r'.itemWord) ∧
      (∀ it ∈ ((r.faces[j]).2.1[k]).map (r.slRR d), it.key ∉ (r.slStubsH d).map Prod.fst) ∧
      ∀ it ∈ NormStep.applyAll (r.slParts d).steps (((r.faces[j]).2.1[k]).map (r.slRR d)),
        it.key ∉ (r.slStubsH d).map Prod.fst := by
  set f := r.faces[j] with hfdef
  have hf : f ∈ r.faces := List.getElem_mem hj
  have hS := slShape_of_denotes hd hu hI ha
  have hFS := slFaceShape_of_denotes hd hu hI ha hfin
  have hcnt := sl_hub_counts hd hu ha
  obtain ⟨hRR, hFc⟩ := sb_RR_of_denotes (K := K) hd
  have hdc : d < r.graph.count := ha.1
  have hRL : r.graph.R (r.graph.L d) = r.graph.F d := by rw [← hFS.RF, (hRR _ (hFc d hdc)).2]
  have hFF : r.graph.F (r.graph.F d) = d := by
    show r.graph.L (r.graph.R (r.graph.F d)) = d
    rw [hFS.RF]; exact ha.2.1
  obtain ⟨y, hy, hcol, hyd⟩ := leafAt_of_applies hd ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have eL : ∀ z, (e (st.S.left z)).val = r.graph.L (e z) := hL
  have eR : ∀ z, (e (st.S.right z)).val = r.graph.R (e z) := hR
  set b := r.sbKeyBound
  -- the face as a face of the state
  obtain ⟨ds, R₀, rd, hm⟩ := face_match_of_denotes hd hf
  have hwhite : ∀ w ∈ ds, st.C.faceColour w = false := by
    obtain ⟨L, -, hmem, hwh⟩ := face_white_of_denotes hd hu hf
    obtain ⟨-, j₀, -, hds, -⟩ := hm
    intro w hw
    rw [hds, List.mem_rotate] at hw
    exact hwh w ((hmem w).mpr (mem_face_of_dartsOf e hw))
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length (dartsOf_val_norm e f.1 hlt)
    simpa using this
  have hlenE : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hkD : k < (dartsOf e f.1).length := by omega
  obtain ⟨u, A, B, hu', hAB, tr, htr, G, hE, hG⟩ := entry_delim hd hu hs hf hm hwhite k hk hkD
  set D := dartsOf e f.1 with hD
  set w := D[k] with hw
  set w' := (D.rotate (D.length - 1))[k]'(by simp; omega) with hw'
  set c := st.S.right w' with hc
  -- the white corner belongs to the face of `w`, which is not `W`
  have hcyc := face_dartsOf_cycle hd hu hf
  have hww : SymPlGH.Decision.Even.Open.facePerm st.S w' = w := by
    have := cycle_rotate_pred_sl hcyc k hkD
    rw [hw', this]; exact Equiv.apply_symm_apply _ _
  have hlc : st.S.left c = w := hww
  have hwf : (e w).val ∈ f.1 := mem_face_of_dartsOf e (List.getElem_mem hkD)
  have hew : (e w).val = f.1[k]'(by omega) := by
    have := congrArg (·[k]?) (dartsOf_val_norm e f.1 hlt)
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hkD, List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  obtain ⟨hw₁, hw₂, hw₃⟩ := hW₀ (by omega)
  have hlc₁ : (e (st.S.left c)).val ≠ r.graph.R d := by rw [hlc, hew]; exact hw₁
  have hlc₂ : (e (st.S.left c)).val ≠ r.graph.L d := by rw [hlc, hew]; exact hw₂
  have hlc₃ : (e (st.S.left c)).val ≠ r.graph.F (r.graph.L d) := by rw [hlc, hew]; exact hw₃
  have hw'mem : w' ∈ ds := by
    obtain ⟨-, j₀, -, hds, -⟩ := hm
    rw [hds, List.mem_rotate]
    exact List.mem_rotate.mp (List.getElem_mem _)
  have hcw : st.black c = false := by rw [hc, OState.black_right]; exact hwhite w' hw'mem
  obtain ⟨hyu, hAl, hA0, hBh, hB0⟩ := sl_corner_avoid hd hu ha hy hcol hyd hu' hAB hcw hlc₁ hlc₂ hlc₃
  -- the black neighbours and the root
  have halt := uinv_altDarts hu hu'
  rw [hAB] at halt
  obtain ⟨hAb, hBb⟩ := altDarts_split halt hcw
  have hrb : st.black u.root = true := hu.records.rootBlack (u.root, u.ds) (List.mem_map_of_mem hu')
  have hPb : st.black (st.S.right y) = true := by
    rw [OState.black_right]
    show st.C.faceColour y = true
    exact hcol
  have hcnP : ∀ z, st.black z = true → z ≠ st.S.right y → st.cname z ≠ st.cname (st.S.right y) :=
    fun z hz hne he => hne (hu.cname_inj z _ hz hPb he)
  have hkP : st.cname (st.S.right y) = r.graph.sbCname (r.graph.R d) := by
    rw [hN _ hPb, eR, hyd]; rfl
  -- the entry: the stretch, then the run
  have hEf : f.2.1[k] = r.stretchItems (e (st.S.right w)).val ++ G := hE
  rw [hEf, List.map_append, List.map_append, Record.applyAll_append_items, List.map_append]
  have hentry : f.2.1[k] ∈ f.2.1 := List.getElem_mem hk
  have hall : ∀ x ∈ f.2.1[k], x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨f, hf, List.mem_flatten.mpr ⟨_, hentry, hx⟩⟩
  have hallS : ∀ x ∈ r.stretchItems (e (st.S.right w)).val, x ∈ r.allItems := fun x hx =>
    hall x (by rw [hEf]; exact List.mem_append_left _ hx)
  have hallG : ∀ x ∈ G, x ∈ r.allItems := fun x hx => hall x (by rw [hEf]; exact List.mem_append_right _ hx)
  have hnd := hI.keysNodup
  have hnd' := shadedLeafOp_keysNodup ops test scale hI hS hcnt hop
  have hprog' : ∃ m, r'.program = r.program ++ m := by
    obtain ⟨m₁, e₁⟩ := sl_program_ext hI d
    obtain ⟨m₂, e₂⟩ := (shadedLeafOp_some ops test scale hop).2.2.2.1
    exact ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc]⟩
  refine triple_append_sl ?_ ?_
  · -- the stretch survives untouched
    have hx₀ : (e w).val ≠ r.graph.R d ∧ (e w).val ≠ r.graph.L d := by
      have hRW : r.graph.R d ∈ (r.slW d).1 := by
        obtain ⟨M, -, hM⟩ := hFS.ends
        exact List.mem_rotate.mp (show r.graph.R d ∈ (endAt r.program (r.slW d) (r.graph.L d)).1 by rw [hM]; simp)
      exact ⟨by rw [hew]; exact hw₁, by rw [hew]; exact hw₂⟩
    have hxc : (e w).val < r.graph.count := (e w).isLt
    have h₁ : (e w).val ≠ d := fun e₁ => (hFS.bigon_out f hf).1 (e₁ ▸ hwf)
    have h₂ : (e w).val ≠ r.graph.F d := fun e₁ => (hFS.bigon_out f hf).2 (e₁ ▸ hwf)
    have hinv := (hRR _ hxc).2
    have hyk : ubKeep r.graph d (r.graph.R (e w).val) = true := by
      rw [ubKeep_iff, hFS.RF]
      refine ⟨fun e₁ => hx₀.1 ?_, fun e₁ => hx₀.2 ?_, fun e₁ => h₁ ?_, fun e₁ => h₂ ?_⟩
      · rw [← hinv, e₁]
      · rw [← hinv, e₁, hFS.RF]
      · rw [← hinv, e₁, (hRR d hdc).2]
      · rw [← hinv, e₁, hRL]
    have hSy : (e (st.S.right w)).val = r.graph.R (e w).val := eR w
    rw [hSy] at hallS ⊢
    have hu₁ := Record.sl_stretch_untouched hI hS hyk
    have hid : (r.stretchItems (r.graph.R (e w).val)).map (r.slRR d) = r.stretchItems (r.graph.R (e w).val) :=
      (List.map_congr_left fun it hit => (hu₁ it hit).1).trans (List.map_id _)
    rw [hid, Record.applyAll_untouched _ _ fun x hx it hit => (hu₁ it hit).2.1 x hx]
    refine ⟨(Coarsens.refl _).of_eq rfl (List.map_congr_left fun it hit => ?_),
      fun it hit => Record.sl_not_stubH (hu₁ it hit).2.1, fun it hit => Record.sl_not_stubH (hu₁ it hit).2.1⟩
    unfold Record.stretchItems at hit
    cases hl : r.stretches.lookup (r.graph.R (e w).val) with
    | none => rw [hl] at hit; simp at hit
    | some l =>
      rw [hl] at hit
      obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
      have hsm := mem_of_lookup' hl
      have ht : g.2 ∈ r.rtrees := List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hsm, List.mem_map.mpr ⟨g, hg, rfl⟩⟩)
      have ht' : g.2 ∈ r'.rtrees := Record.sl_kept_stretch_mem ops test scale hop hfin hsm hyk hg
      exact (sl_kept_word hnd hnd' ht ht' (RTree.key_mem_of_ritems_norm _ it hitg) hprog'
        (sl_node_lt_of_allItems hI (hallS it (by
          unfold Record.stretchItems; rw [hl]; exact List.mem_flatMap.mpr ⟨g, hg, hitg⟩)))).symm
  · -- the run
    obtain ⟨k₀, hk₀, hk₀e⟩ := List.getElem_of_mem htr
    have hroot : (e u.root).val = r.vertexTrees[k₀].1 := by rw [hk₀e]
    have hidx : ∀ z : Dt, z ∈ u.root :: u.ds ↔ k₀ = r.vertexTrees.findIdx fun v =>
        decide (r.graph.SameCycle r.graph.L v.1 (e z).val) := fun z =>
      (sl_sameCycle_iff hd hu hu' hroot z).symm.trans (sl_findIdx_unique hd hu z k₀ hk₀)
    have hFdart : (e (st.S.left (st.S.right y))).val = r.graph.F d := by rw [eL, eR, hyd]; rfl
    have hmemL : st.S.right y ∈ u.root :: u.ds ↔ st.S.left (st.S.right y) ∈ u.root :: u.ds := by
      have cyc : IsCycleList st.S.left⁻¹ (u.root :: u.ds) :=
        hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')
      constructor
      · intro h
        exact uinv_mem_vert_of_sameCycle hu hu' ((Equiv.Perm.sameCycle_inv.mp
          (cyc.sameCycle_of_mem List.mem_cons_self h)).trans ⟨1, by simp⟩)
      · intro h
        exact uinv_mem_vert_of_sameCycle hu hu' ((Equiv.Perm.sameCycle_inv.mp
          (cyc.sameCycle_of_mem List.mem_cons_self h)).trans ⟨-1, by simp⟩)
    have hix : (r.sbParts d).ix = r.vertexTrees.findIdx fun v =>
        decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₁ d)) := rfl
    have hiy : (r.sbParts d).iy = r.vertexTrees.findIdx fun v =>
        decide (r.graph.SameCycle r.graph.L v.1 (r.graph.sbE₂ d)) := rfl
    have hE₁ : r.graph.sbE₁ d = if r.graph.slSide d then r.graph.F d else d := rfl
    have hE₂ : r.graph.sbE₂ d = if r.graph.slSide d then d else r.graph.F d := by
      show r.graph.F (r.graph.sbE₁ d) = _
      rw [hE₁]; split <;> simp [hFF]
    have hGk : ∀ it ∈ G, it.key ∈ tr.keys := fun it hit => RTree.citems_key tr it
      (mem_of_mem_runs (Delim.mem_runs hG) hit)
    have c := Record.sl_seg_count hI hS
    have hkGt : ∀ it ∈ G, (r.vertexTrees.getD k₀ (0, .equality .nil)).2.keys.count it.key ≥ 1 := fun it hit => by
      rw [List.getD_eq_getElem _ _ hk₀, hk₀e]; exact List.count_pos_iff.mpr (hGk it hit)
    by_cases hP : st.S.right y ∈ u.root :: u.ds
    · -- the hub
      have hhubidx : k₀ = if r.graph.slSide d then (r.sbParts d).ix else (r.sbParts d).iy := by
        have := (hidx _).mp (hmemL.mp hP)
        rw [hFdart] at this
        rw [this]
        split <;> rename_i hs₀ <;> simp only [hix, hiy, hE₁, hE₂, hs₀, ↓reduceIte, Bool.false_eq_true]
      have hlive₀ : tr.Live := (hI.normal.1 _ htr).live
      have hnd₀ : tr.keys.Nodup := Record.sb_tree_keys_nodup hI
        (List.mem_append_left _ (List.mem_map_of_mem htr))
      have hcn₀ : tr.cornerNames.Nodup := vertex_cornerNames_nodup_sl hd hu htr
      have hendL : ∀ x, A.getLast?.map st.cname = some x → x ≠ st.cname (st.S.right y) := by
        intro x hx
        rcases hAb with rfl | ⟨A₀, a, rfl, hab⟩
        · simp at hx
        · simp only [List.getLast?_concat, Option.map_some, Option.some.injEq] at hx
          rw [← hx]
          exact hcnP a hab (hAl a (by simp))
      have hendR : ∀ x, B.head?.map st.cname = some x → x ≠ st.cname (st.S.right y) := by
        intro x hx
        rcases hBb with rfl | ⟨b', B₀, rfl, hbb⟩
        · simp at hx
        · simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
          rw [← hx]
          exact hcnP b' hbb (hBh b' (by simp))
      have hc₀ : (A = [] ∨ B = []) → r.graph.sbCname (e u.root).val ≠ st.cname (st.S.right y) := by
        intro hAB0 he₁
        have hne : u.root ≠ st.S.right y := by
          rcases hAB0 with h₀ | h₀
          · exact hA0 h₀
          · exact hB0 h₀
        exact hcnP u.root hrb hne (by rw [hN _ hrb]; exact he₁)
      -- the re-rooted run
      have hDel : ∀ r'' : ℕ, ((e u.root).val ≠ r'' → r.graph.sbCname r'' ∈ tr.cornerNames) →
          ∃ c₁ c₂, Delim c₁ c₂ (G.map fun it => it.reroot b (sbRerootAt r.graph b ((e u.root).val, tr) r'').2)
            (sbRerootAt r.graph b ((e u.root).val, tr) r'').1.2.citems ∧
            c₁ ≠ some (st.cname (st.S.right y)) ∧ c₂ ≠ some (st.cname (st.S.right y)) ∧
            (sbRerootAt r.graph b ((e u.root).val, tr) r'').1.2.Live := by
        intro r'' hk
        unfold sbRerootAt
        split
        · refine ⟨_, _, ?_, fun e₁ => hendL _ e₁ rfl, fun e₁ => hendR _ e₁ rfl, hlive₀⟩
          simpa [RItem.reroot] using hG
        · rename_i hne
          refine ⟨_, _, Delim.rerootIn b _ _ tr (hk hne) hnd₀ hcn₀ hG, ?_, ?_, ?_⟩
          · cases hA' : A.getLast? with
            | none =>
              have hA0' : A = [] := List.getLast?_eq_none_iff.mp hA'
              simp only [Option.map_none, rerootLeft, ne_eq, Option.some.injEq]
              exact fun e₁ => hc₀ (Or.inl hA0') e₁
            | some a =>
              simp only [Option.map_some, rerootLeft]
              split
              · simp
              · exact fun e₁ => hendL _ (by rw [hA']; rfl) (Option.some.inj e₁)
          · cases hB' : B.head? with
            | none =>
              have hB0' : B = [] := List.head?_eq_none_iff.mp hB'
              simp only [Option.map_none, rerootRight, ne_eq, Option.some.injEq]
              exact fun e₁ => hc₀ (Or.inr hB0') e₁
            | some x =>
              simp only [Option.map_some, rerootRight]
              split
              · simp
              · exact fun e₁ => hendR _ (by rw [hB']; rfl) (Option.some.inj e₁)
          · exact RTree.rerootIn_live b _ tr _ hlive₀ trivial (by simp [RTree.leaves])
      have hget : r.vertexTrees.getD k₀ (0, .equality .nil) = ((e u.root).val, tr) := by
        rw [List.getD_eq_getElem _ _ hk₀, hk₀e]
      have hnodeG : ∀ it ∈ G, it.node < r.program.length := fun it hit => sl_node_lt_of_allItems hI (hallG it hit)
      cases hs₀ : r.graph.slSide d
      · -- the hub is `y`
        rw [hs₀] at hhubidx
        simp only [Bool.false_eq_true, ↓reduceIte] at hhubidx
        have hvy : (r.sbParts d).vy = sbRerootAt r.graph b ((e u.root).val, tr)
            (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) := by
          rw [← hget, hhubidx]; rfl
        have hrootY := hS.rootY
        rw [← hhubidx, hget] at hrootY
        obtain ⟨c₁, c₂, hD₁, h₁, h₂, hl₁⟩ := hDel _ hrootY
        rw [← hvy] at hD₁ hl₁
        have hQ : r.graph.sbCname (r.graph.sbQ d) = st.cname (st.S.right y) := by
          rw [hkP]
          show r.graph.sbCname (r.graph.R (r.graph.sbE₁ d)) = _
          rw [hE₁, hs₀]; rfl
        have hY : (r.sbY d) = tr := by unfold Record.sbY; rw [← hhubidx, hget]
        have hrr : G.map (r.slRR d) = G.map fun it => it.reroot b (r.sbParts d).vy.2 := by
          refine List.map_congr_left fun it hit => ?_
          have cc := c it.key
          have hkY : 0 < (r.sbY d).keys.count it.key := by rw [hY]; exact List.count_pos_iff.mpr (hGk it hit)
          show RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) = _
          refine RItem.reroot_eq_self _ fun hm => ?_
          have hm' : (it.reroot b (r.sbParts d).vy.2).key ∈ (r.sbX d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
          rcases RItem.reroot_key_cases b (r.sbParts d).vy.2 it with e₂ | e₂
          · rw [e₂] at hm'; have := List.count_pos_iff.mpr hm'; omega
          · rw [e₂] at hm'
            have := r.keys_lt_sbKeyBound _ (Record.slX_mem hS) _ hm'
            omega
        have hrun := Record.sl_hub_run_coarse ops test scale hI hS hcnt hfin hop (Grr := G.map (r.slRR d))
          (c₁ := c₁) (c₂ := c₂) (by simp only [hs₀, Bool.false_eq_true, ↓reduceIte]; rw [hrr]; exact hD₁)
          (by simp only [hs₀, Bool.false_eq_true, ↓reduceIte]; rw [hQ]; exact h₁)
          (by simp only [hs₀, Bool.false_eq_true, ↓reduceIte]; rw [hQ]; exact h₂)
          (by simp only [hs₀, Bool.false_eq_true, ↓reduceIte]; exact hl₁)
          (fun it hit => by
            obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
            have : (r.slRR d it₀).node = it₀.node := by
              show (RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it₀)).node = _
              unfold RItem.reroot; split <;> split <;> (try split) <;> (try split) <;> rfl
            rw [this]; exact hnodeG it₀ hit₀)
        have hV : (G.map (r.slRR d)).map (r.slVf d) = G.map r.itemWord := by
          rw [List.map_map]
          exact List.map_congr_left fun it hit => by
            simp only [Function.comp_apply]
            rw [Record.sl_Vf_rr hI d (hallG it hit), Record.sl_flag_word hI d (hnodeG it hit)]
        rw [hV] at hrun
        exact hrun
      · -- the hub is `x`
        rw [hs₀] at hhubidx
        simp only [↓reduceIte] at hhubidx
        have hvx : (r.sbParts d).vx = sbRerootAt r.graph b ((e u.root).val, tr)
            (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) := by
          rw [← hget, hhubidx]; rfl
        have hrootX := hS.rootX
        rw [← hhubidx, hget] at hrootX
        obtain ⟨c₁, c₂, hD₁, h₁, h₂, hl₁⟩ := hDel _ hrootX
        rw [← hvx] at hD₁ hl₁
        have hP' : r.graph.sbCname (r.graph.sbP d) = st.cname (st.S.right y) := by
          rw [hkP]
          show r.graph.sbCname (r.graph.R (r.graph.sbE₂ d)) = _
          rw [hE₂, hs₀]; rfl
        have hX : (r.sbX d) = tr := by unfold Record.sbX; rw [← hhubidx, hget]
        have hrr : G.map (r.slRR d) = G.map fun it => it.reroot b (r.sbParts d).vx.2 := by
          refine List.map_congr_left fun it hit => ?_
          have cc := c it.key
          have hkX : 0 < (r.sbX d).keys.count it.key := by rw [hX]; exact List.count_pos_iff.mpr (hGk it hit)
          have hny : it.key ∉ (r.sbParts d).vy.2 := fun hm => by
            have hm' : it.key ∈ (r.sbY d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
            have := List.count_pos_iff.mpr hm'; omega
          show RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) = _
          rw [RItem.reroot_eq_self (it := it) _ hny]
        have hrun := Record.sl_hub_run_coarse ops test scale hI hS hcnt hfin hop (Grr := G.map (r.slRR d))
          (c₁ := c₁) (c₂ := c₂) (by simp only [hs₀, ↓reduceIte]; rw [hrr]; exact hD₁)
          (by simp only [hs₀, ↓reduceIte]; rw [hP']; exact h₁)
          (by simp only [hs₀, ↓reduceIte]; rw [hP']; exact h₂)
          (by simp only [hs₀, ↓reduceIte]; exact hl₁)
          (fun it hit => by
            obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
            have : (r.slRR d it₀).node = it₀.node := by
              show (RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it₀)).node = _
              unfold RItem.reroot; split <;> split <;> (try split) <;> (try split) <;> rfl
            rw [this]; exact hnodeG it₀ hit₀)
        have hV : (G.map (r.slRR d)).map (r.slVf d) = G.map r.itemWord := by
          rw [List.map_map]
          exact List.map_congr_left fun it hit => by
            simp only [Function.comp_apply]
            rw [Record.sl_Vf_rr hI d (hallG it hit), Record.sl_flag_word hI d (hnodeG it hit)]
        rw [hV] at hrun
        exact hrun
    · -- a vertex the move keeps
      have hk₀x : k₀ ≠ (r.sbParts d).ix ∧ k₀ ≠ (r.sbParts d).iy := by
        have hnP : k₀ ≠ r.vertexTrees.findIdx fun v => decide (r.graph.SameCycle r.graph.L v.1 (r.graph.F d)) :=
          fun e₁ => hP (hmemL.mpr ((hidx _).mpr (by rw [hFdart]; exact e₁)))
        have hnY : k₀ ≠ r.vertexTrees.findIdx fun v => decide (r.graph.SameCycle r.graph.L v.1 d) :=
          fun e₁ => hyu ((hidx _).mpr (by rw [hyd]; exact e₁))
        rw [hix, hiy, hE₁, hE₂]
        split <;> exact ⟨by assumption, by assumption⟩
      have hO : ∀ it ∈ G, it.key ∈ r.sbOtherVKeys d := by
        intro it hit
        refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD k₀ (0, .equality .nil), List.mem_map.mpr ⟨k₀, ?_, rfl⟩, ?_⟩
        · simp [hk₀, hk₀x.1, hk₀x.2]
        · rw [List.getD_eq_getElem _ _ hk₀, hk₀e]; exact hGk it hit
      have hun : ∀ it ∈ G, r.slRR d it = it ∧ ∀ x ∈ (r.slParts d).steps, it.key ∉ x.touched := by
        intro it hit
        have cc := c it.key
        have hpos := List.count_pos_iff.mpr (hO it hit)
        obtain ⟨hu₂, nx', ny'⟩ := Record.sl_key_untouched hI hS (Record.sl_seg_lt hI hS (κ := it.key) (by omega))
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
          (fun hm => by have := List.count_pos_iff.mpr hm; omega)
        refine ⟨?_, hu₂⟩
        unfold Record.slRR; rw [RItem.reroot_eq_self _ ny', RItem.reroot_eq_self _ nx']
      have hid : G.map (r.slRR d) = G := (List.map_congr_left fun it hit => (hun it hit).1).trans (List.map_id _)
      rw [hid, Record.applyAll_untouched _ _ fun x hx it hit => (hun it hit).2 x hx]
      refine ⟨(Coarsens.refl _).of_eq rfl (List.map_congr_left fun it hit => ?_),
        fun it hit => Record.sl_not_stubH (hun it hit).2, fun it hit => Record.sl_not_stubH (hun it hit).2⟩
      have hk₀t : r.vertexTrees[k₀].2 ∈ r'.rtrees :=
        Record.sl_kept_vertex_mem ops test scale hop hfin hk₀ hk₀x.1 hk₀x.2
      have htr' : tr ∈ r'.rtrees := by rw [hk₀e] at hk₀t; exact hk₀t
      have htr₀ : tr ∈ r.rtrees := List.mem_append_left _ (List.mem_map.mpr ⟨_, htr, rfl⟩)
      exact (sl_kept_word hnd hnd' htr₀ htr' (hGk it hit) hprog' (sl_node_lt_of_allItems hI (hallG it hit))).symm


theorem coarsens_reverse_sl {V W : RItem → Word} (F : List RItem → List RItem) :
    ∀ L : List (List RItem), (∀ l ∈ L, Coarsens (l.map V) ((F l).map W)) →
      Coarsens (L.reverse.flatten.map V) ((L.map F).reverse.flatten.map W)
  | [], _ => Coarsens.nil
  | l :: L, hL => by
    simp only [List.reverse_cons, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_append, List.map_cons]
    exact (coarsens_reverse_sl F L fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')).append (hL l List.mem_cons_self)

/-- **(S4) A face other than `W`, carried through the move, merges the strings of its reading** to those of its
reading after the move. -/
theorem sl_other_words {Kt₂ : OpenKit} {letters₂ : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt₂ letters₂ bank Gen) (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ)
    {r' : Record} (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (ha : Applies r .shadedLeaf d) (hfin : r.graph.slFinal d = false)
    (hop : shadedLeafOpAt ops test scale r d = some r') :
    ∀ (i : ℕ) (hi : i < r.faces.length), i ≠ Section14Record.faceOf r (r.graph.L d) →
      ∃ B : List (List Word), B.flatten = (Record.faceReading r.faces[i]).map r.itemWord ∧
        B.map List.flatten = (Record.faceReading (r.slFi d r.faces[i])).map r'.itemWord := by
  intro i hi hiW
  have hco : Coarsens ((Record.faceReading r.faces[i]).map r.itemWord)
      ((Record.faceReading (r.slFi d r.faces[i])).map r'.itemWord) := by
    unfold Record.faceReading Record.slFi renumberFace
    refine coarsens_reverse_sl (fun e => NormStep.applyAll (r.slParts d).steps (e.map (r.slRR d))) _
      fun l hl => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    have hFS := slFaceShape_of_denotes hd hu hI ha hfin
    have hRW : r.graph.R d ∈ (r.slW d).1 := by
      obtain ⟨M, -, hM⟩ := hFS.ends
      have : r.graph.R d ∈ (endAt r.program (r.slW d) (r.graph.L d)).1 := by rw [hM]; simp
      exact List.mem_rotate.mp this
    have hFL := sl_FL_mem hd hu hI hFS
    have hnotW : ∀ x ∈ (r.faces[i]).1, x ∉ (r.slW d).1 := fun x hx hxW =>
      hiW (sb_face_idx_unique (ds := Prod.fst) hI.facesNodup.1 ([], [], 0) hi hFS.W_lt
        (by rw [List.getD_eq_getElem _ _ hi]; exact hx) hxW)
    refine (sl_entry_coarse ops test scale hd hu hI hs ha hfin hop hi hk fun hk' => ?_).1
    have hm := hnotW _ (List.getElem_mem hk')
    exact ⟨fun e₁ => hm (e₁ ▸ hRW), fun e₁ => hm (e₁ ▸ hFS.L_mem), fun e₁ => hm (e₁ ▸ hFL)⟩
  obtain ⟨B, h₁, h₂⟩ := hco
  exact ⟨B, h₁.symm, h₂.symm⟩

end Entries

end SymPlGH.Paper.Section14Record
