module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLStart
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsFlipFacts

/-!
# From the cups of the trees of the left side to the record before the juxtaposition (proof of Lemma 14.23)

After the cups of the trees of the left side, the rotation of the first content past the string of all the trees of
the left side, the exchange of the faces into single entries and the exchange of the sides of the new keys are a
row of operations that keep the runs of the diagram and end at the record before the juxtaposition
(`Record.LeftState.finish`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem leftTaken_sub_keys : ∀ (fs : List (Bool × RTree)) (keys : List ℕ),
    (fs.filter fun f => !f.1).length ≤ keys.length → ∀ κ ∈ leftTaken fs keys, κ ∈ keys
  | [], _, _ => by simp [leftTaken]
  | f :: fs, keys, hl => by
    unfold leftTaken
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte]
      exact leftTaken_sub_keys fs keys (by simpa [List.filter_cons, hf] using hl)
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hl' : (fs.filter fun f => !f.1).length + 1 ≤ keys.length := by
        simpa [List.filter_cons, hf] using hl
      intro κ hκ
      cases keys with
      | nil => simp at hl'
      | cons a t =>
        simp only [List.mem_cons, List.headD_cons, List.tail_cons] at hκ ⊢
        rcases hκ with rfl | hκ
        · exact .inl rfl
        · exact .inr (leftTaken_sub_keys fs t (by simp at hl'; omega) κ hκ)

theorem farCup_cross : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ it ∈ farCup fs keys nodes, ∃ v, (it.key, v) ∈ ((crossCup fs keys nodes).map Prod.snd).flatMap RTree.crossingsKI
  | [], _, _ => by simp [farCup]
  | f :: fs, keys, nodes => by
    unfold farCup crossCup
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte]; exact farCup_cross fs keys nodes
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      cases hn : nodes.headD none with
      | none => intro it hit; exact farCup_cross fs keys.tail nodes.tail it hit
      | some p =>
        intro it hit
        rcases List.mem_append.mp hit with hit | hit
        · obtain ⟨v, hv⟩ := farCup_cross fs keys.tail nodes.tail it hit
          exact ⟨v, by simp only [List.map_cons, List.flatMap_cons]; exact List.mem_append_right _ hv⟩
        · simp only [List.mem_singleton] at hit
          subst hit
          exact ⟨false, by simp [RTree.crossingsKI]⟩

theorem nearCup_cross (rl : RItem → RItem) : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    ∀ it ∈ nearCup rl fs keys nodes, (∃ g ∈ fs, ∃ it₀ ∈ g.2.ritems, it = rl it₀) ∨
      ∃ v, (it.key, v) ∈ ((crossCup fs keys nodes).map Prod.snd).flatMap RTree.crossingsKI
  | [], _, _ => by simp [nearCup]
  | f :: fs, keys, nodes => by
    unfold nearCup crossCup
    by_cases hf : f.1
    · simp only [hf, ↓reduceIte]
      intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
        exact .inl ⟨f, List.mem_cons_self, it₀, h₀, rfl⟩
      · rcases nearCup_cross rl fs keys nodes it hit with ⟨g, hg, h'⟩ | h'
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
        · exact .inr h'
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      cases hn : nodes.headD none with
      | none =>
        intro it hit
        rcases nearCup_cross rl fs keys.tail nodes.tail it hit with ⟨g, hg, h'⟩ | h'
        · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
        · exact .inr h'
      | some p =>
        intro it hit
        rcases List.mem_cons.mp hit with rfl | hit
        · exact .inr ⟨false, by simp [RTree.crossingsKI]⟩
        · rcases nearCup_cross rl fs keys.tail nodes.tail it hit with ⟨g, hg, h'⟩ | ⟨v, hv⟩
          · exact .inl ⟨g, List.mem_cons_of_mem _ hg, h'⟩
          · exact .inr ⟨v, by simp only [List.map_cons, List.flatMap_cons]; exact List.mem_append_right _ hv⟩

section End

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

set_option maxHeartbeats 1000000 in
/-- **From the record after the cups of the trees of the left side to the record before the juxtaposition.** -/
theorem Record.LeftState.finish (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt)
    (hFS : SBFaceShape r d)
    (hWL : Cat.WordsListed (r.sbF d ops).program) (hOW : Cat.OldWords (r.sbF d ops).program)
    {ta₁ : List Item} {x₀ : CExpr P.R.signature} {s : Record} {ws : WordProgram} {k : ℕ}
    (st : Record.LeftState Cat r d ops ta₁ x₀ s [] ws k (r.sbLeftPieces d)
      ((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 ++
        ((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true))
      ((r.sbSide2b d false ++ (r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++
        nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)
      (r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1)) :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (s :: rs) ∧ rs.getLastD s = r.sbPreMerge d ops ∧
      Record.WrapFacts Cat K (r.sbPreMerge d ops) ∧
      ∀ κ p p', (κ, p) ∈ Record.crossingItems (r.sbPreMerge d ops) →
        (κ, p') ∈ Record.crossingItems (r.sbPreMerge d ops) → p = p' := by
  have hp := st.prog ops
  have he := st.exprs ops
  have hfa : r.sbI₁ d < s.faces.length := by rw [st.flen]; exact hFS.i₁_lt
  -- the keys
  have hT : ∀ κ ∈ leftTaken (r.sbJI d) (r.sbLeftKeys d), κ ∈ r.sbLeftKeys d := by
    refine leftTaken_sub_keys _ _ ?_
    rw [Record.sbLeftKeys, List.length_map, List.length_range]
    exact (leftNodes_length _ _).2.symm.le
  obtain ⟨tk₁, -⟩ := Record.sbRr_treeFacts ops hI h (s := r.sbRr d ops) rfl rfl rfl
  have hKI : ∀ t : RTree, ∀ x ∈ t.crossingsKI, ∃ y ∈ t.crossingsKN, y.1 = x.1 := by
    intro t x hx
    have hk : x.1 ∈ t.crossingsKN.map Prod.fst := by
      rw [← RTree.crossingsKI_map_fst]; exact List.mem_map_of_mem hx
    exact List.mem_map.mp hk
  have hX : ∀ x ∈ (r.sbRrTrees d).map Prod.snd |>.flatMap RTree.crossingsKI, x.1 < 2 * r.sbKeyBound := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, hy1⟩ := hKI t x hx
    rw [← hy1]
    exact tk₁ y (List.mem_flatMap.mpr ⟨t, List.mem_append_left _ ht, hy⟩)
  have hZ : ∀ x ∈ (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.crossingsKI,
      x.1 < 2 * r.sbKeyBound := by
    intro x hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y, hy, hy1⟩ := hKI t x hx
    rw [← hy1]
    exact tk₁ y (List.mem_flatMap.mpr ⟨t, List.mem_append_right _ ht, hy⟩)
  have hFl := Record.sbPreFlip_flip ops hX hZ hT
  -- the rotation past the string of the trees of the left side
  obtain ⟨hn₀', -, -, -, hn₁, -, -, -, hn₂, hF₂₀, -, hfl₂, -, -, -, -, -, -, hc₄₀, -, -, -, -, E₃, -⟩ :=
    Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS
  have hRot : ∃ sR : Record, ∃ rsR : List Record, List.IsChain (Record.RunLink Cat K) (s :: rsR) ∧
      rsR.getLastD s = sR ∧ sR = { s with faces := sR.faces } ∧ sR.faces.length = s.faces.length ∧
      Record.faceReading (sR.faces.getD (r.sbI₁ d) ([], [], 0)) =
        (farCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 ++
          ((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)) ++ (r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ∧
      Record.faceContent sR (r.sbI₁ d) = (r.sbPr₄ d ops).contentOf 0 ∧
      (∀ f, f ≠ r.sbI₁ d → sR.faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0)) ∧
      Record.WrapFacts Cat K sR := by
    have hsLLd : (r.sbParts d).sLL = pushAll (r.sbParts d).sL.2
        (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)) := rfl
    cases hP₃ : (r.sbParts d).sLL.1 with
    | none =>
      have hP₃' := hP₃
      rw [hsLLd] at hP₃'
      have h1 : (r.sbParts d).sL.1.filterMap id = [] := by simpa using pushAll_none_iff _ _ hP₃'
      have h2 := leftNodes_none (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) h1
      have hLI : r.sbLeftItems d = [] := by
        unfold Record.sbLeftItems
        refine List.flatMap_eq_nil_iff.mpr fun g hg => ?_
        have hc : g.2.contour = [] := List.flatMap_eq_nil_iff.mp h2 g hg
        have h1' := RTree.zitems_fst g.2
        have h2' := RTree.zitems_snd g.2
        rw [hc] at h2'
        have : g.2.zitems = [] := List.map_eq_nil_iff.mp h2'
        rw [this] at h1'; exact h1'.symm
      have hLP : r.sbLeftPieces d = [] := by
        have := length_sbLeftPieces r d
        rw [h2] at this
        exact List.length_eq_zero_iff.mp this
      have e3 : r.sbPr₃ d ops = r.sbPr₂ d ops := by
        unfold Record.sbPr₃; rw [hP₃]; rfl
      refine ⟨s, [], .singleton s, rfl, rfl, rfl, ?_, ?_, fun f _ => rfl, st.wf⟩
      · rw [st.rd₁, hLI]; simp
      · rw [st.con₁, hLP, hc₄₀, e3]; rfl
    | some P₃ =>
      have S₃ := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 hn₂
      have KK := Record.FaceKeep.sbCupsP (Cat := Cat) (K := K) 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 hn₂ (by omega)
      have hFpr := KK.found hF₂₀
      have hfpr : 0 < (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).faces.length := by rw [S₃.faces]; omega
      obtain ⟨hcon, hex⟩ := Record.rotItemFace_node ops hFpr hfpr P₃ false
      have e3 : r.sbPr₃ d ops = (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).rotItemFace ops 0 (.node P₃ false) := by
        unfold Record.sbPr₃; rw [hP₃]; rfl
      rw [← e3] at hcon hex
      have hexF := E₃.getElem?_mg hex
      have hext₃ : (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).Extends (r.sbF d ops) :=
        (Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops S₃.nodes 0 (.node P₃ false)).ext.trans_mg
          (e3 ▸ E₃)
      obtain ⟨m₃, hm₃⟩ := hext₃.program
      obtain ⟨hwL, hbL, -, -⟩ := Record.sb_pieceWords hI d
      obtain ⟨c, hc, -⟩ := sbF_program r d ops
      have hPl : P₃ < (r.sb d).program.length := by
        obtain ⟨mL, hmL⟩ := Record.sb_program_grow_sLL hI d
        obtain ⟨-, -, hacc', -, -⟩ := pushAll_spec (Record.sb_sL_spec hI d).2.1
          (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)) (by
            intro x hx
            simp only [List.mem_map, List.mem_filterMap, id] at hx
            obtain ⟨q, ⟨o, ho, rfl⟩, rfl⟩ := hx
            exact (Record.sb_sL_spec hI d).2.2 _ ho)
        have h' : (pushAll (r.sbParts d).sL.2 (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false))).1 =
            some P₃ := by rw [← hsLLd]; exact hP₃
        have := hacc' P₃ h'
        rw [← hsLLd] at this
        rw [hmL, List.length_append]; omega
      have l₁ : (r.sbScratch d).program.length ≤ (r.sbPr₁ d ops).program.length :=
        (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀').ext.programLength_le
      have l₂ : (r.sbPr₁ d ops).program.length ≤ (r.sbPr₂ d ops).program.length :=
        (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) hn₁).ext.programLength_le
      have l₀ : (r.sb d).program.length ≤ (r.sbScratch d).program.length := le_refl _
      have l₄ : (r.sbPr₂ d ops).program.length ≤ (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).program.length := S₃.ext.programLength_le
      have hn : ((Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).program.word P₃).length = (((r.sbLeftItems d).map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord).length := by
        calc ((Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).program.word P₃).length = ((r.sbF d ops).program.word P₃).length := by
              rw [hm₃, word_prefix _ _ _ (by omega)]
          _ = ((r.sb d).program.word P₃).length := by rw [hc, word_prefix _ _ _ hPl]
          _ = ((r.sbLeftPieces d).flatMap (r.sb d).program.word).length := by rw [hwL P₃ hP₃]
          _ = ((r.sbLeftPieces d).flatMap s.program.word).length := by
              congr 1
              exact List.flatMap_congr fun q hq => by rw [hp, hc, word_prefix _ _ _ (hbL q hq)]
          _ = _ := by rw [← st.wordsA, itemsWord_fwdItems']; simp [List.flatMap]
      obtain ⟨hL, FR, -⟩ := Record.rotWrap_link st.wf (hp ▸ hWL) (hp ▸ hOW) hfa st.rd₁
        (c'' := (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).exprs.length + 4) (n := ((Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).program.word P₃).length)
        (by rw [st.con₁]; show s.exprs[_]? = _; rw [he]; exact hexF)
        (by rw [st.con₁]; have : (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).contentOf 0 < (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).exprs.length := Record.found_lt S₃.nodes hFpr; omega) hn
      refine ⟨_, [_], .cons_cons hL (.singleton _), rfl, rfl, ?_, ?_, ?_, fun f hf => ?_, FR⟩
      · show (s.faces.set _ _).length = _; rw [List.length_set]
      · show Record.faceReading ((s.faces.set (r.sbI₁ d) _).getD (r.sbI₁ d) ([], [], 0)) = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfa, Option.getD_some, faceReading_single]
      · show ((s.faces.set (r.sbI₁ d) _).getD (r.sbI₁ d) ([], [], 0)).2.2 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfa, Option.getD_some, hc₄₀, hcon]
      · show (s.faces.set (r.sbI₁ d) _).getD f ([], [], 0) = _
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]
  obtain ⟨sR, rsR, hchR, hlastR, hshR, hlenR, hrR, hcR, hothR, FsR⟩ := hRot
  have hvR : sR.vertexTrees = s.vertexTrees := by rw [hshR]
  have hne : r.sbI₂ d ≠ r.sbI₁ d := Ne.symm hFS.ne
  obtain ⟨SD, hrF, hcF⟩ := Record.sbPreFlip_same (Cat := Cat) ops hI h hR hFS
      (by rw [hvR]; have e := hshR; rw [st.shape] at e; exact e)
      (by rw [hvR, st.vtrees]) (by rw [hlenR, st.flen]) hrR hcR
      (by rw [hothR _ hne, st.rd₂]; simp [stretchItemsOf])
      (by unfold Record.faceContent; rw [hothR _ hne]; exact st.con₂)
      (fun f h₁ h₂ => by rw [hothR f h₁, st.others f h₁ h₂]) hT
  have hch₂ : List.IsChain (Record.RunLink Cat K) (rsR.getLastD s :: [r.sbPreFlip d ops, r.sbPreMerge d ops]) := by
    rw [hlastR]
    exact .cons_cons (Record.RunLink.same SD) (.cons_cons (Record.FlipItems.runLink hFl) (.singleton _))
  obtain ⟨hchain, hlast⟩ := links_append hchR hch₂
  -- the facts of the row at the record before the juxtaposition
  have hpR : sR.program = (r.sbF d ops).program := by rw [hshR]; exact hp
  have heR : sR.exprs = (r.sbF d ops).exprs := by rw [hshR]; exact he
  have hstR : sR.stretches = r.stretches := by rw [hshR]; exact st.stretches ops
  have hvtF : (r.sbPreFlip d ops).vertexTrees = sR.vertexTrees := by rw [hvR, st.vtrees]; rfl
  have hlenF : (r.sbPreFlip d ops).faces.length = sR.faces.length := SD.len
  have hpF : (r.sbPreFlip d ops).program = sR.program := by rw [hpR]; rfl
  have heF : (r.sbPreFlip d ops).exprs = sR.exprs := by rw [heR]; rfl
  have FpF : Record.WrapFacts Cat K (r.sbPreFlip d ops) := by
    refine Record.wrapFacts_of_faces FsR hpF heF hvtF (by rw [hstR]; rfl) hlenF
      (fun f => by rw [hrF f]) (fun f hf => ?_) (SD.face_cover (fun f => ?_) FsR.cover)
    · obtain ⟨t, ht, hw⟩ := FsR.words f (by rw [← hlenF]; exact hf)
      refine ⟨t, by rw [hcF f, exprLegs_congr (V := r.sbPreFlip d ops) (s := sR) hpF heF]; exact ht, ?_⟩
      rw [hrF f, Record.itemWord_congr_trees (s := sR) (s' := r.sbPreFlip d ops) hpF hvtF
        (by rw [hstR]; rfl)]
      rw [hpF]; exact hw
    · rw [hcF f, exprLegs_congr (V := r.sbPreFlip d ops) (s := sR) hpF heF]
  -- the items read at the new keys are sides of new crossings
  have hS2 : ∀ κ' ∈ r.sbNewKeys d, 2 * r.sbKeyBound ≤ κ' := by
    intro κ' hκ'
    simp only [Record.sbNewKeys, Record.sbLeftKeys, List.mem_cons, List.mem_map, List.mem_range] at hκ'
    rcases hκ' with rfl | ⟨i, -, rfl⟩ <;> omega
  have hold : ∀ it ∈ r.allItems, ((relabel r.sbKeyBound (r.sbRrKeys d)) it).key ∉ r.sbNewKeys d := fun it hit hm => by
    have h1 := hS2 _ hm
    have h2 := relabel_key_lt (B := r.sbKeyBound) (N := r.sbRrKeys d) (key_lt_of_allItems' hit)
    omega
  have hfaceItem : ∀ f < r.faces.length, ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)), it ∈ r.allItems :=
    fun f hf it hit => List.mem_flatMap.mpr ⟨_, by rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _,
      (faceReading_mem_iff _ _).mp hit⟩
  have e1 : Record.faceReading (r.faces.getD (r.sbI₁ d) ([], [], 0)) = r.sbRot₁ d ++ r.sbY₁ d :=
    Record.faceReading_rot_split (hI.facesNodup.2.2 _ (sbF₁_mem hFS)) hFS.q_mem
      (stretchItemsOf (r.sbParts d).I).length
  have e2 : Record.faceReading (r.faces.getD (r.sbI₂ d) ([], [], 0)) = r.sbRot₂ d ++ (r.sbRest₂ d ++ r.sbZ₂ d) :=
    Record.faceReading_rot_split (hI.facesNodup.2.2 _ (sbF₂_mem hFS)) hFS.p_mem
      (stretchItemsOf (r.sbParts d).J).length
  have hinvF : ∀ κ v, (κ, v) ∈ ((r.sbSideCross d ++ crossCup (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map
      Prod.snd).flatMap RTree.crossingsKI → ((Record.crossingInvs (r.sbPreFlip d ops)).lookup κ).isSome := by
    intro κ v hm
    refine Option.isSome_iff_ne_none.mpr (lookup_ne_none_of_mem (v := v) ?_)
    unfold Record.crossingInvs
    rw [Record.trees_split]
    simp only [Record.sbPreFlip, Record.sbPreMerge, Record.stretchTrees, List.map_append, List.flatMap_append]
    exact List.mem_append_left _ (List.mem_append_right _ (by simpa [List.flatMap_append] using hm))
  have hside2b : ∀ c, ∀ it ∈ r.sbSide2b d c, ((Record.crossingInvs (r.sbPreFlip d ops)).lookup it.key).isSome := by
    intro c it hit
    unfold Record.sbSide2b at hit
    cases hsI : (r.sbParts d).sI.1 with
    | none => rw [hsI] at hit; simp at hit
    | some p =>
      rw [hsI] at hit
      simp only [List.mem_singleton] at hit
      subst hit
      refine hinvF _ false ?_
      unfold Record.sbSideCross; rw [hsI]; simp [RTree.crossingsKI]
  have hS : ∀ it ∈ (r.sbPreFlip d ops).allItems, it.key ∈ r.sbNewKeys d → it.side.isSome →
      ((Record.crossingInvs (r.sbPreFlip d ops)).lookup it.key).isSome := by
    intro it hit hk _
    obtain ⟨f, hf, hit⟩ := (mem_allItems_faces _ it).mp hit
    rw [hrF f] at hit
    by_cases h₁ : f = r.sbI₁ d
    · rw [h₁, hrR] at hit
      simp only [List.mem_append, List.mem_map] at hit
      rcases hit with (hit | (hit | hit)) | ⟨it₀, hit₀, rfl⟩
      · obtain ⟨v, hv⟩ := farCup_cross _ _ _ it hit
        exact hinvF _ v (by simp only [List.map_append, List.flatMap_append]; exact List.mem_append_right _ hv)
      · obtain ⟨it₀, hit₀, rfl⟩ := hit
        exfalso; refine hold it₀ ?_ hk
        refine hfaceItem _ hFS.i₁_lt it₀ ?_
        rw [e1, Record.sbRot₁_split hI hFS hR.1]
        simp only [List.mem_append] at hit₀ ⊢
        rcases hit₀ with h' | h'
        · exact .inr h'
        · exact .inl (.inl h')
      · exact hside2b true it hit
      · exfalso; refine hold it₀ ?_ hk
        unfold Record.sbLeftItems at hit₀
        obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.mp hit₀
        exact Record.sbJI_items_mem hI hFS hR.1 hR.2 it₀ (List.mem_flatMap.mpr ⟨g, (List.mem_filter.mp hg).1, hg'⟩)
    · by_cases h₂ : f = r.sbI₂ d
      · rw [h₂, hothR _ hne, st.rd₂] at hit
        simp only [List.mem_append, List.map_nil, stretchItemsOf, List.flatMap_nil, List.append_nil] at hit
        rcases hit with (hit | hit) | hit
        · exact hside2b false it hit
        · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
          exfalso; refine hold it₀ ?_ hk
          refine hfaceItem _ hFS.i₂_lt it₀ ?_
          rw [e2, Record.sbRot₂_split hI hFS hR.2]
          simp only [List.mem_append] at hit₀ ⊢
          rcases hit₀ with (h' | h') | h'
          · exact .inr (.inl h')
          · exact .inr (.inr h')
          · exact .inl (.inl h')
        · rcases nearCup_cross _ _ _ _ it hit with ⟨g, hg, it₀, hit₀, rfl⟩ | ⟨v, hv⟩
          · exfalso; refine hold it₀ ?_ hk
            exact Record.sbJI_items_mem hI hFS hR.1 hR.2 it₀ (List.mem_flatMap.mpr ⟨g, hg, hit₀⟩)
          · exact hinvF _ v (by simp only [List.map_append, List.flatMap_append]; exact List.mem_append_right _ hv)
      · rw [hothR f h₁, st.others f h₁ h₂] at hit
        exfalso
        have hfr : f < r.faces.length := by rw [← st.flen, ← hlenR]; rw [← hlenF]; exact hf
        rw [Record.sbRrE_getD ops hfr, faceReading_mapItems] at hit
        obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
        exact hold it₀ (hfaceItem f hfr it₀ hit₀) hk
  have FpM := hFl.wrapFacts FpF hS
  refine ⟨_, hchain, by rw [hlast]; rfl, FpM, fun κ p p' h₁ h₂ => ?_⟩
  have e : ∀ x, x ∈ Record.crossingItems (r.sbPreMerge d ops) ↔ x ∈ Record.crossingItems s := by
    intro x
    rw [hFl.crossings x]
    have htr : (r.sbPreFlip d ops).trees = s.trees := by
      unfold Record.trees; rw [hvtF, hvR, show (r.sbPreFlip d ops).stretches = s.stretches from
        (st.stretches ops).symm ▸ rfl]
    unfold Record.crossingItems; rw [htr]
  exact st.key (.inl ((e _).mp h₁)) (.inl ((e _).mp h₂))

/-- **The row of the runs of the shaded bigon up to the juxtaposition**: from the record before the move to the
record before the juxtaposition, a row of operations that keep the runs of the diagram. -/
theorem Record.sbPreMerge_runs (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour) (hF : Cat.FlatCat)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops)) (hP : PlusInv Cat K r)
    (hFC : FaceCover Cat K r) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (r :: rs) ∧ rs.getLastD r = r.sbPreMerge d ops ∧
      Record.WrapFacts Cat K (r.sbPreMerge d ops) ∧
      ∀ κ p p', (κ, p) ∈ Record.crossingItems (r.sbPreMerge d ops) →
        (κ, p') ∈ Record.crossingItems (r.sbPreMerge d ops) → p = p' := by
  obtain ⟨hHead, F⟩ := Record.sbHead_links ops hI h hfs hFS hCat hNew hK htr hRF hcovF hP hFC
  obtain ⟨rs₁, ta₁, x₀, hch₁, st₀⟩ :=
    Record.sbLeft_start ops hI h hR hfs hFS hCat hNew hK hF hRF hcovF hP hWL hOW F
  obtain ⟨rs₂, hch₂, stL⟩ := Record.LeftState.run ops hI h hR hfs hFS hF hK hRF (hWL _) (hOW _) _ _ _ _ _ _ _ _ _ st₀
  have key : leftKeysAt (2 * r.sbKeyBound + 1 + 0) (leftNodes (r.sbParts d).sI.2 (r.sbJI d)).1.length =
      r.sbLeftKeys d := by
    simp [leftKeysAt, Record.sbLeftKeys]; rfl
  rw [key, List.nil_append, List.nil_append] at stL
  obtain ⟨rs₃, hch₃, hlast₃, FpM, hcuM⟩ := Record.LeftState.finish ops hI h hR hfs hFS (hWL _) (hOW _) stL
  obtain ⟨c₁₂, l₁₂⟩ := links_append hch₁ hch₂
  have hch₃' : List.IsChain (Record.RunLink Cat K) ((rs₁ ++ rs₂).getLastD (r.sbRrE d ops) :: rs₃) := by
    rw [l₁₂]; exact hch₃
  obtain ⟨c₁₃, l₁₃⟩ := links_append c₁₂ hch₃'
  have hH : List.IsChain (Record.RunLink Cat K) (r :: [r.sbR d ops, r.sbRr d ops, r.sbRrE d ops]) := hHead
  have hc' : List.IsChain (Record.RunLink Cat K)
      ([r.sbR d ops, r.sbRr d ops, r.sbRrE d ops].getLastD r :: (rs₁ ++ rs₂ ++ rs₃)) := c₁₃
  obtain ⟨c, l⟩ := links_append hH hc'
  refine ⟨_, c, ?_, ?_, ?_⟩
  · rw [l]
    show (rs₁ ++ rs₂ ++ rs₃).getLastD (r.sbRrE d ops) = _
    rw [l₁₃, l₁₂]
    exact hlast₃
  · exact FpM
  · exact hcuM

/-- **The facts of the record before the juxtaposition** that the merge takes: the two faces across the bigon
tracked, one node a crossing key, the crossing nodes in the program, the faces covered and the items keyed. -/
theorem Record.sbPreMerge_facts (hI : RunInv K r) (h : SBShape r d)
    (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (htr : Cat.TransColour) (hF : Cat.FlatCat)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops)) (hP : PlusInv Cat K r)
    (hFC : FaceCover Cat K r) (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) :
    ∃ tB tD : List Item, Record.FaceTrack K (r.sbPreMerge d ops) (r.sbI₂ d) (r.sbRead₂ d) tB ∧
      Record.FaceTrack K (r.sbPreMerge d ops) (r.sbI₁ d) (r.sbRead₁ d) tD ∧
      (∀ κ p p', (κ, p) ∈ Record.crossingItems (r.sbPreMerge d ops) →
        (κ, p') ∈ Record.crossingItems (r.sbPreMerge d ops) → p = p') ∧
      (∀ κ p, (κ, p) ∈ Record.crossingItems (r.sbPreMerge d ops) → p < (r.sbPreMerge d ops).program.length) ∧
      FaceCover Cat K (r.sbPreMerge d ops) ∧ ((r.sbPreMerge d ops).allItems.map RItem.vacPair).Nodup := by
  obtain ⟨-, -, -, F, hcu⟩ := Record.sbPreMerge_runs ops hI h hR hfs hFS hCat hNew hK htr hF hRF hcovF hP hFC hWL hOW
  have hlen : (r.sbPreMerge d ops).faces.length = r.faces.length := by
    show (((r.sbRrE d ops).faces.set _ _).set _ _).length = _
    rw [List.length_set, List.length_set, Record.sbRrE_faces, List.length_map]
  have hf₁ : r.sbI₁ d < (r.sbPreMerge d ops).faces.length := by rw [hlen]; exact hFS.i₁_lt
  have hf₂ : r.sbI₂ d < (r.sbPreMerge d ops).faces.length := by rw [hlen]; exact hFS.i₂_lt
  have hkeyed : ∀ f < (r.sbPreMerge d ops).faces.length,
      ((Record.faceReading ((r.sbPreMerge d ops).faces.getD f ([], [], 0))).map RItem.vacPair).Nodup := by
    intro f hf
    have hnd := F.keyed
    rw [allItems_pairs_eq] at hnd
    have hm : (r.sbPreMerge d ops).faces.getD f ([], [], 0) ∈ (r.sbPreMerge d ops).faces := by
      rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _
    have := (List.nodup_flatMap.mp hnd).1 _ hm
    exact (List.Perm.map _ (faceReading_perm _)).nodup_iff.mpr this
  obtain ⟨tB, hlB, hwB⟩ := F.words _ hf₂
  obtain ⟨tD, hlD, hwD⟩ := F.words _ hf₁
  have hrB : Record.faceReading ((r.sbPreMerge d ops).faces.getD (r.sbI₂ d) ([], [], 0)) = r.sbRead₂ d := by
    rw [Record.sbPreMerge_getD₂ ops hFS, faceReading_single]
  have hrD : Record.faceReading ((r.sbPreMerge d ops).faces.getD (r.sbI₁ d) ([], [], 0)) = r.sbRead₁ d := by
    rw [Record.sbPreMerge_getD₁ ops hFS, faceReading_single]
  refine ⟨tB, tD, ⟨hf₂, hrB, hlB, by rw [hwB, hrB], by rw [← hrB]; exact hkeyed _ hf₂⟩,
    ⟨hf₁, hrD, hlD, by rw [hwD, hrD], by rw [← hrD]; exact hkeyed _ hf₁⟩, hcu,
    fun κ p hc => F.crossLt κ p hc, F.cover, F.keyed⟩

end End

end SymPlGH.Paper.Section14Record
