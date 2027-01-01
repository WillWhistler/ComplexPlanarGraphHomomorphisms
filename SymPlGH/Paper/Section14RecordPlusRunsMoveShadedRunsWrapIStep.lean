module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapI
public import SymPlGH.Paper.Section14RecordMoveShadedCupsPieces
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvContentLetters
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBlock

/-!
# The cup of the string of `I`, on the runs (Lemma 14.40)

The items of `I`, re-rooted, read the pieces of the string of `I` one by one, and the node of the string reads them
all (`Record.sbI_words`). So the cups of the pieces of the string of `I` on the second content, with the crossing
`2b`, followed by the rotation of the second content past the string of `I`, are two operations that keep the runs
of the diagram and the facts of the row, and the nodes of the strings of the trees of the left side stay unused
(`Record.sbWrapI_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section WrapI

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

/-- **The words of the items of `I`**: the node of the string of `I` and its pieces read the items of `I`,
re-rooted. -/
theorem Record.sbI_words (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hFS : SBFaceShape r d) {s : Record}
    (hp : s.program = (r.sbF d ops).program) (hv : s.vertexTrees = r.sbRrTrees d) (hst : s.stretches = r.stretches)
    {p : ℕ} (hsI : (r.sbParts d).sI.1 = some p) :
    s.program.word p = ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap
        s.itemWord ∧
      itemsWord s.program (fwdItems (r.sbIPieces d)) =
        ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord := by
  set l := stretchContour (r.sbParts d).I with hl
  obtain ⟨c, hc, -⟩ := sbF_program r d ops
  have hsP : s.program = (r.sb d).program ++ c := by rw [hp, hc]
  obtain ⟨mR, hmR⟩ := (Record.sb_extends hI d).program
  have hsR : s.program = r.program ++ (mR ++ c) := by rw [hsP, hmR, List.append_assoc]
  obtain ⟨-, hFI⟩ := Record.sb_pieceHyps hI d (ws' := s.program) ⟨c, hsP⟩
  obtain ⟨hpw, -⟩ := flatMap_word_of_forall₂ hFI
  obtain ⟨-, -, hwI, hbI⟩ := Record.sb_pieceWords hI d
  have hall₁ : ∀ x ∈ r.sbRot₁ d, x ∈ r.allItems := fun x hx =>
    List.mem_flatMap.mpr ⟨_, sbF₁_mem hFS, rot_mem_flatten _ _ _ (.inl hx)⟩
  have hwit : s.itemWord = (r.sbRr d ops).itemWord :=
    Record.itemWord_congr_trees (s := r.sbRr d ops) (s' := s) hp hv hst
  have hz : ∀ z ∈ stretchZ (r.sbParts d).I,
      s.itemWord (relabel r.sbKeyBound (r.sbRrKeys d) z.1) = crossWord s.program z.2.1 z.2.2 := by
    intro z hzm
    obtain ⟨f, hf, hzf⟩ := List.mem_flatMap.mp hzm
    have hft : f.2 ∈ r.trees := r.mem_trees_lookup _ f hf
    have hz1 : z.1 ∈ r.allItems := by
      apply hall₁
      rw [Record.sbRot₁_split hI hFS hR.1, ← stretchZ_fst]
      exact List.mem_append_right _ (List.mem_map_of_mem hzm)
    have hzl : z.2.1 < r.program.length := by
      have hm : z.2 ∈ l := by rw [hl, ← stretchZ_snd]; exact List.mem_map_of_mem hzm
      obtain ⟨g, hg, hx⟩ := List.mem_flatMap.mp hm
      exact RTree.contour_below g.2 (Record.fine_stretch hI _ g hg).1 _ hx
    rw [hwit, Record.sbRr_itemWord hI h ops hz1, Record.zitems_itemWord hI.keysNodup hft z hzf]
    unfold crossWord
    rw [hsR, word_prefix _ _ _ hzl]
  have hMvw : ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord =
      itemsString s.program l := by
    rw [← stretchZ_fst, List.map_map, List.flatMap_map, hl, ← stretchZ_snd]
    unfold itemsString
    rw [List.flatMap_map]
    exact List.flatMap_congr fun z hzm => hz z hzm
  have hpl : p < (r.sb d).program.length := by
    obtain ⟨-, -, hP⟩ := Record.sb_sI_spec hI d
    obtain ⟨mL, hmL⟩ := Record.sb_program_grow_sLL hI d
    obtain ⟨-, -, ⟨mI, hmI⟩, -⟩ := Record.sb_sLL_spec hI d
    have := hP p hsI
    rw [hmL, hmI, List.length_append, List.length_append]; omega
  have hYp : s.program.word p = (r.sbIPieces d).flatMap s.program.word := by
    rw [hsP, word_prefix _ _ _ hpl, hwI p hsI]
    exact List.flatMap_congr fun q hq => (word_prefix _ _ _ (hbI q hq)).symm
  refine ⟨by rw [hYp, hpw, hMvw], ?_⟩
  rw [itemsWord_fwdItems', hMvw, ← hpw]
  simp [List.flatMap]

/-- **The cup of the string of `I` and the rotation of the second content past the string keep the runs of the
diagram and the facts of the row**; the nodes of the strings of the trees of the left side stay unused. -/
theorem Record.sbWrapI_step (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hF : Cat.FlatCat) (hK : K.DetachedLocal) (hRF : RunInv K (r.sbF d ops))
    (hcovF : Record.Covered Cat K (r.sbF d ops))
    (hWL : Cat.WordsListed (r.sbF d ops).program) (hOW : Cat.OldWords (r.sbF d ops).program)
    {s : Record} (Fs : Record.WrapFacts Cat K s) (hp : s.program = (r.sbF d ops).program)
    (he : s.exprs = (r.sbF d ops).exprs) (hv : s.vertexTrees = r.sbRrTrees d) (hst : s.stretches = r.stretches)
    (hall : ∀ it ∈ s.allItems, it.key < 2 * r.sbKeyBound) {ta₁ ta₂ : List Item}
    (htr₁ : Record.FaceTrack K s (r.sbI₁ d) ((r.sbY₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (r.sbRot₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta₁)
    (htr₂ : Record.FaceTrack K s (r.sbI₂ d) (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ta₂)
    (hin₂ : ∀ it ∈ ta₂, it.InProgram r.program)
    (hc₂ : Record.faceContent s (r.sbI₂ d) = (r.sbPr₂ d ops).contentOf 1)
    (hno : Record.NoOcc Cat K s r.program.length (r.sbF d ops).program.length)
    {p : ℕ} (hsI : (r.sbParts d).sI.1 = some p) :
    ∃ s₄ : Record, List.IsChain (Record.RunLink Cat K)
        [s, s.cupWrap (r.sbI₂ d) (r.sbI₁ d) ([] ++ ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ [⟨2 * r.sbKeyBound, some false, p⟩] ++ (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))))
          (((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ [⟨2 * r.sbKeyBound, some true, p⟩] ++ []) ((Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).contentOf 1) (2 * r.sbKeyBound) p, s₄] ∧
      Record.WrapFacts Cat K s₄ ∧
      Record.NoOcc Cat K s₄ (r.sbParts d).sI.2.length (r.sbF d ops).program.length ∧
      s₄.program = s.program ∧ s₄.exprs = s.exprs ∧
      s₄.vertexTrees = s.vertexTrees ++ [(0, .crossing (2 * r.sbKeyBound) p false (.equality .nil))] ∧
      s₄.stretches = s.stretches ∧ s₄.faces.length = s.faces.length ∧
      Record.faceReading (s₄.faces.getD (r.sbI₂ d) ([], [], 0)) =
        (⟨2 * r.sbKeyBound, some false, p⟩ :: (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))) ++ ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) ∧
      Record.faceContent s₄ (r.sbI₂ d) = (r.sbPr₄ d ops).contentOf 1 ∧
      Record.faceReading (s₄.faces.getD (r.sbI₁ d) ([], [], 0)) = ((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ [⟨2 * r.sbKeyBound, some true, p⟩] ∧
      Record.faceContent s₄ (r.sbI₁ d) = Record.faceContent s (r.sbI₁ d) ∧
      (∀ f, f ≠ r.sbI₁ d → f ≠ r.sbI₂ d → s₄.faces.getD f ([], [], 0) = s.faces.getD f ([], [], 0)) ∧
      s₄ = { s with vertexTrees := s₄.vertexTrees, faces := s₄.faces } ∧
      ∀ f, (s₄.faces.getD f ([], [], 0)).1 = (s.faces.getD f ([], [], 0)).1 := by
  have Hy := Record.sbWrapI_hyps ops hI h hR hfs hFS hF hRF hcovF hWL hOW Fs hp he hv hst hall htr₁ htr₂ hin₂ hc₂
    hno hsI
  have hWLs : Cat.WordsListed s.program := hp ▸ hWL
  have hOWs : Cat.OldWords s.program := hp ▸ hOW
  have hne : r.sbI₂ d ≠ r.sbI₁ d := Ne.symm hFS.ne
  have hfa : r.sbI₂ d < s.faces.length := htr₂.fi_lt
  have hfW : r.sbI₁ d < s.faces.length := htr₁.fi_lt
  obtain ⟨H, C⟩ := Record.cupWrap_data Fs hK hWLs hOWs Hy
  have hL₁ := Record.cupWrap_link Fs hK hWLs hOWs Hy
  obtain ⟨x₀, hx₀, hX⟩ := Record.sbCupI_expAt (Cat := Cat) ops hI hfs hFS hRF hcovF hWL hOW hp he htr₂.legs hc₂
    hsI
  obtain ⟨hYw, hpnw⟩ := Record.sbI_words ops hI h hR hFS hp hv hst hsI
  have hlegs' : s.exprLegs K ((Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).contentOf 1) =
      some ([], ([] : List Item) ++ fwdItems (r.sbIPieces d) ++ dualRevItems (r.sbIPieces d) ++ ta₂) := by
    rw [exprLegs_congr hp he]; exact hX.2
  have F₃ := Record.cupWrap_facts Fs hK hWLs hOWs Hy hlegs' rfl htr₂.words hpnw hYw
  set s₃ := s.cupWrap (r.sbI₂ d) (r.sbI₁ d) ([] ++ ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ [⟨2 * r.sbKeyBound, some false, p⟩] ++ (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))))
    (((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ [⟨2 * r.sbKeyBound, some true, p⟩] ++ []) ((Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).contentOf 1) (2 * r.sbKeyBound) p with hs₃
  -- the nodes of the strings of the left side stay unused
  obtain ⟨⟨mr, hmr⟩, -, hPI⟩ := Record.sb_sI_spec hI d
  have hloI : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hmr, List.length_append]; omega
  have hno₃ : Record.NoOcc Cat K s₃ (r.sbParts d).sI.2.length (r.sbF d ops).program.length :=
    Record.NoOcc.cupSub H C (le_of_eq (by rw [hp]))
      (fun q h₁ h₂ => strDelay_out (by rw [hp]; exact h₂) (fun hm => by omega))
      (fun q h₁ h₂ hpos B => hno q (by omega) h₂ hpos B)
  -- the rotation past the string of `I`
  obtain ⟨hn₀, -, -, -, hn₁, -, -, -, hn₂, -, -, -, -, hn₃, hF₃, hfl₃, -, -, -, -, -, -, -, -, E₄⟩ :=
    Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS
  have S₃ := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 hn₃
  have KK := Record.FaceKeep.sbCupsP (Cat := Cat) (K := K) 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 hn₃
    (by omega)
  have hFpr := KK.found hF₃
  have hfpr : 1 < (Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).faces.length := by
    rw [S₃.faces]; omega
  obtain ⟨hcon, hex⟩ := Record.rotItemFace_node ops hFpr hfpr p false
  have e4 : r.sbPr₄ d ops = (Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0
      (r.sbPr₃ d ops)).rotItemFace ops 1 (.node p false) := by
    unfold Record.sbPr₄; rw [hsI]; rfl
  rw [← e4] at hcon hex
  have hexF := E₄.getElem?_mg hex
  have l₁ : (r.sbScratch d).program.length ≤ (r.sbPr₁ d ops).program.length :=
    (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀).ext.programLength_le
  have l₂ : (r.sbPr₁ d ops).program.length ≤ (r.sbPr₂ d ops).program.length :=
    (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) hn₁).ext.programLength_le
  have l₃ : (r.sbPr₂ d ops).program.length ≤ (r.sbPr₃ d ops).program.length :=
    (Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops hn₂ 0 (r.sbLeftPieces d)
      (r.sbParts d).sLL.1).ext.programLength_le
  have l₄ := S₃.ext.programLength_le
  have l₀ : (r.sbParts d).sI.2.length ≤ (r.sbScratch d).program.length := by
    show _ ≤ (r.sb d).program.length
    obtain ⟨mL, hmL⟩ := Record.sb_program_grow_sLL hI d
    obtain ⟨-, -, ⟨mI, hmI⟩, -⟩ := Record.sb_sLL_spec hI d
    rw [hmL, hmI, List.length_append, List.length_append]; omega
  have hpP := hPI p hsI
  have hext₃ : (Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).Extends
      (r.sbF d ops) :=
    (Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops S₃.nodes 1 (.node p false)).ext.trans_mg (e4 ▸ E₄)
  obtain ⟨m₄, hm₄⟩ := hext₃.program
  have hMvK : ∀ it ∈ ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))), it.key ≠ 2 * r.sbKeyBound := by
    intro it hit
    refine (hall it ?_).ne
    have hr : it ∈ Record.faceReading (s.faces.getD (r.sbI₁ d) ([], [], 0)) := by
      rw [htr₁.reading, Record.sbRot₁_split hI hFS hR.1]
      simp only [List.map_append, List.mem_append]
      exact .inr (.inr hit)
    unfold Record.allItems
    exact List.mem_flatMap.mpr ⟨_, by rw [List.getD_eq_getElem _ _ hfW]; exact List.getElem_mem _,
      (faceReading_mem_iff _ _).mp hr⟩
  have hMvW : ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s₃.itemWord = ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord :=
    List.flatMap_congr fun it hit => cupWrap_itemWord_ne s _ _ _ _ _ _ _ (hMvK it hit)
  have hpw : (Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).program.word p = s.program.word p := by
    rw [hp, hm₄]; exact (word_prefix _ _ _ (by omega)).symm
  have hr₃ : Record.faceReading (s₃.faces.getD (r.sbI₂ d) ([], [], 0)) =
      ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ (⟨2 * r.sbKeyBound, some false, p⟩ :: (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))) := by
    rw [hs₃, cupWrap_getD_A s _ _ _ _ _ _ _ hne hfa, faceReading_single]; simp
  have hc₃' : Record.faceContent s₃ (r.sbI₂ d) = (Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).contentOf 1 := cupWrap_content_A s _ _ _ _ _ _ _ hne hfa
  have hlen₃ : s₃.faces.length = s.faces.length := cupWrap_faces_length s _ _ _ _ _ _ _ hfa hfW
  have hfa₃ : r.sbI₂ d < s₃.faces.length := by rw [hlen₃]; exact hfa
  obtain ⟨hL₂, F₄, Yr, Cr, RC⟩ := Record.rotWrap_link F₃ hWLs hOWs hfa₃ hr₃
    (c'' := (Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).exprs.length + 4) (n := ((Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).program.word p).length)
    (by rw [hc₃']; show s.exprs[_]? = _; rw [he]; exact hexF)
    (by rw [hc₃']; have := Record.found_lt S₃.nodes hFpr; omega)
    (by rw [hMvW, ← hYw, hpw])
  refine ⟨_, .cons_cons hL₁ (.cons_cons hL₂ (.singleton _)), F₄,
    Record.NoOcc.rot RC (le_of_eq (by show _ = s.program.length; rw [hp])) hno₃, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · show (s₃.faces.set _ _).length = _
    rw [List.length_set, hlen₃]
  · show Record.faceReading ((s₃.faces.set (r.sbI₂ d) _).getD (r.sbI₂ d) ([], [], 0)) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfa₃, Option.getD_some, faceReading_single]
  · show ((s₃.faces.set (r.sbI₂ d) _).getD (r.sbI₂ d) ([], [], 0)).2.2 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfa₃, Option.getD_some, hcon]
  · show Record.faceReading ((s₃.faces.set (r.sbI₂ d) _).getD (r.sbI₁ d) ([], [], 0)) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD, hs₃,
      cupWrap_getD_W s _ _ _ _ _ _ _ hfa hfW, faceReading_single]
    simp
  · show ((s₃.faces.set (r.sbI₂ d) _).getD (r.sbI₁ d) ([], [], 0)).2.2 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne, ← List.getD_eq_getElem?_getD, hs₃,
      cupWrap_getD_W s _ _ _ _ _ _ _ hfa hfW]
    rfl
  · intro f h₁ h₂
    show (s₃.faces.set (r.sbI₂ d) _).getD f ([], [], 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h₂), ← List.getD_eq_getElem?_getD, hs₃,
      cupWrap_getD_O s _ _ _ _ _ _ _ h₂ h₁]
  · intro f
    show ((s₃.faces.set (r.sbI₂ d) _).getD f ([], [], 0)).1 = _
    by_cases hf₂ : f = r.sbI₂ d
    · subst hf₂
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfa₃, Option.getD_some]
      show (s₃.faces.getD (r.sbI₂ d) ([], [], 0)).1 = _
      rw [hs₃, cupWrap_getD_A s _ _ _ _ _ _ _ hne hfa]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf₂), ← List.getD_eq_getElem?_getD, hs₃]
      by_cases hf₁ : f = r.sbI₁ d
      · subst hf₁; rw [cupWrap_getD_W s _ _ _ _ _ _ _ hfa hfW]
      · rw [cupWrap_getD_O s _ _ _ _ _ _ _ hf₂ hf₁]

end WrapI

end SymPlGH.Paper.Section14Record
