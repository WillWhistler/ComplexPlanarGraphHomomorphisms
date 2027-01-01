module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapLEnd
public import SymPlGH.Paper.Section14RecordWiringSeriesWrap
public import SymPlGH.Paper.Section14RecordWiringSeriesKindsCups

/-!
# The left side of the row of the shaded bigon sends the old occurrences back (Lemma 14.39 (b), (d))

From the record after the head of the row (`Record.sbRrE`) to the record before the juxtaposition
(`Record.sbPreMerge`), the operations of the row are the rotations of the pipeline (`Record.RotContent`), the placed
cups with their crossings (`Record.cupWrap`, a transfer of the runs whose old nodes include those of the program before
the move), the cups of the trees of the left side, a record with the same diagram and the flip of the items
(`Record.FlipItems`); each sends the occurrences of the old nodes back (`Record.sbWrapI_step_occs`,
`Record.LeftState.cup_occs`, `Record.LeftState.run_occs`, `Record.sbLeft_start_occs`, `Record.LeftState.finish_occs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Left

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} {d : ℕ}

include Cat in
/-- The program of the move extends that of the record before it. -/
theorem sbF_len_ge (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) :
    r.program.length ≤ (r.sbF d ops).program.length := by
  obtain ⟨more, hmore⟩ := (Record.sb_extends_sbF (Cat := Cat) ops hI hfs hFS).program
  rw [hmore]; simp

/-- **The cup of the string of `I` and the rotation of the second content past the string keep the runs of the
diagram and the facts of the row**; the nodes of the strings of the trees of the left side stay unused. -/
theorem Record.sbWrapI_step_occs (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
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
      (PlusRunInvW Cat K s → Record.OldOccs Cat K r.program.length s s₄) ∧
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
  have hNs : r.program.length ≤ s.program.length := by rw [hp]; exact sbF_len_ge (Cat := Cat) ops hI hfs hFS
  obtain ⟨hL₂, F₄, Yr, Cr, RC⟩ := Record.rotWrap_link F₃ hWLs hOWs hfa₃ hr₃
    (c'' := (Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).exprs.length + 4) (n := ((Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).program.word p).length)
    (by rw [hc₃']; show s.exprs[_]? = _; rw [he]; exact hexF)
    (by rw [hc₃']; have := Record.found_lt S₃.nodes hFpr; omega)
    (by rw [hMvW, ← hYw, hpw])
  refine ⟨_, .cons_cons hL₁ (.cons_cons hL₂ (.singleton _)), fun hrw =>
    (Record.OldOccs.of_back (hL₁.plusRunInvW hrw) hNs
      (Record.cupWrap_oldOccBack Fs hK hWLs hOWs Hy hrw (N := r.program.length)
        (fun q hq => strDelay_out (by rw [hp]; exact (lt_of_lt_of_le hq (sbF_len_ge (Cat := Cat) ops hI hfs hFS))) (fun hm => by omega))).1).trans
      (RC.oldOccs hNs), F₄,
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

/-- **The cup of a tree of the left side** with a string: the cups of its pieces nested in the middle of those so
far, with its crossing taken between the faces, keep the runs of the diagram and the record between two steps. -/
theorem Record.LeftState.cup_occs (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hF : Cat.FlatCat) (hK : K.DetachedLocal) (hRF : RunInv K (r.sbF d ops))
    (hWL : Cat.WordsListed (r.sbF d ops).program) (hOW : Cat.OldWords (r.sbF d ops).program)
    {ta₁ : List Item} {x₀ : CExpr P.R.signature} {s : Record} {f : Bool × RTree}
    {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ} {A₁ B₁ N₂ : List RItem}
    {CrD : List (ℕ × RTree)} (st : Record.LeftState Cat r d ops ta₁ x₀ s (f :: fs) ws k Prev A₁ B₁ N₂ CrD)
    (hf : f.1 = false) {Y : ℕ} (hY : (pushAll ws f.2.contour).1 = some Y) :
    ∃ s₃ : Record, Record.RunLink Cat K s s₃ ∧ (PlusRunInvW Cat K s → Record.OldOccs Cat K r.program.length s s₃) ∧
      Record.LeftState Cat r d ops ta₁ x₀ s₃ fs (pushAll ws f.2.contour).2 (k + 1)
        (Prev ++ pushAllPieces ws f.2.contour) (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (⟨(2 * r.sbKeyBound + 1 + k), some false, Y⟩ :: B₁) (N₂ ++ [⟨(2 * r.sbKeyBound + 1 + k), some true, Y⟩])
        (CrD ++ [(0, .crossing (2 * r.sbKeyBound + 1 + k) Y false (.equality .nil))]) := by
  have hRI := Record.sbRr_rerootItems hI h ops
  have hp := st.prog
  have he := st.exprs
  have hst := st.stretches
  have hBs : Backward s.program := st.wf.backward
  have hWLs : Cat.WordsListed s.program := hp ▸ hWL
  have hOWs : Cat.OldWords s.program := hp ▸ hOW
  set c := f.2.contour with hcdef
  -- the tree
  have hfJI := st.fsSub f List.mem_cons_self
  have hft : f.2 ∈ r.trees := by
    rcases List.mem_append.mp hfJI with h' | h'
    · exact r.mem_trees_lookup _ f h'
    · exact r.mem_trees_lookup _ f h'
  have hndt : f.2.keys.Nodup := (List.nodup_flatMap.mp hI.keysNodup).1 _ hft
  obtain ⟨mws, hmws⟩ := st.wsExt
  have hwsR : r.program.length ≤ ws.length := by rw [hmws, List.length_append]; omega
  have hlb : ∀ x ∈ c, x.1 < ws.length := fun x hx => by
    have := RTree.contour_below f.2 (Record.fine_tree hI hft).1 x hx
    omega
  -- the program
  have hln : leftNodes ws (f :: fs) = ((pushAll ws c).1 :: (leftNodes (pushAll ws c).2 fs).1,
      (leftNodes (pushAll ws c).2 fs).2) := by
    simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]; rfl
  obtain ⟨more, hmore⟩ := st.ext
  rw [hln] at hmore
  obtain ⟨m₂, hm₂⟩ := leftNodes_prefix (pushAll ws c).2 fs
  have hext : ∃ more, s.program = (pushAll ws c).2 ++ more := ⟨m₂ ++ more, by rw [hmore, hm₂, List.append_assoc]⟩
  obtain ⟨⟨mw, hmw⟩, hBw', hacc, hwY, -⟩ := pushAll_spec st.wsB c hlb
  have hlohi : ws.length ≤ (pushAll ws c).2.length := by rw [hmw, List.length_append]; omega
  have hsl : (pushAll ws c).2.length ≤ s.program.length := by
    obtain ⟨m, hm⟩ := hext; rw [hm, List.length_append]; omega
  obtain ⟨C, off, I⟩ := pushAll_strInv hF hBs st.wsB c hlb hext Y hY
  obtain ⟨-, hspec⟩ := pushAllPieces_spec st.wsB c hlb
  -- the items of the tree with the entries of its contour
  have hkB : ∀ κ, κ < r.sbKeyBound → rerootKey r.sbKeyBound (r.sbRrKeys d) κ < 2 * r.sbKeyBound := by
    intro κ hκ; unfold rerootKey; split <;> omega
  have hz : ∀ z ∈ f.2.zitems, z.1.node = z.2.1 ∧ z.1.key < r.sbKeyBound ∧
      Record.sideDual s ((relabel r.sbKeyBound (r.sbRrKeys d)) z.1).key ((relabel r.sbKeyBound (r.sbRrKeys d)) z.1).sideCode = z.2.2 ∧
      (∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r) ∧
      (z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r) ∧
      s.itemWord ((relabel r.sbKeyBound (r.sbRrKeys d)) z.1) = crossWord s.program z.2.1 z.2.2 := by
    intro z hzf
    obtain ⟨hnode, -⟩ := RTree.zitems_inv f.2 hndt z hzf
    have hsd : Record.sideDual r z.1.key z.1.sideCode = z.2.2 := Record.sideDual_zitems hI.keysNodup hft hzf
    have hritem : z.1 ∈ f.2.ritems := by rw [← RTree.zitems_fst]; exact List.mem_map_of_mem hzf
    obtain ⟨k₁, k₂⟩ := RTree.ritems_kn f.2 z.1 hritem
    have hc' : ∀ b, z.1.side = some b → (z.1.key, z.1.node) ∈ Record.crossingItems r :=
      fun b hb => List.mem_flatMap.mpr ⟨f.2, hft, k₁ b hb⟩
    have hr' : z.1.side = none → ∃ e, (z.1.key, z.1.node, e) ∈ Record.readoutItems r := fun hb => by
      obtain ⟨e, he'⟩ := k₂ hb; exact ⟨e, List.mem_flatMap.mpr ⟨f.2, hft, he'⟩⟩
    have hkey' : z.1.key < r.sbKeyBound := by
      cases hs : z.1.side with
      | none => obtain ⟨e, he'⟩ := hr' hs; exact hRI.readKeys _ he'
      | some b => exact hRI.crossKeys _ (hc' b hs)
    have hk2 : ((relabel r.sbKeyBound (r.sbRrKeys d)) z.1).key < 2 * r.sbKeyBound := by rw [relabel_key_eq]; exact hkB _ hkey'
    have hall : z.1 ∈ r.allItems := Record.sbJI_items_mem hI hFS hR.1 hR.2 z.1
      (List.mem_flatMap.mpr ⟨f, hfJI, hritem⟩)
    have hzl : z.2.1 < r.program.length := by rw [← hnode]; exact Record.item_node_lt hI hall
    refine ⟨hnode, hkey', ?_, hc', hr', ?_⟩
    · rw [st.sdOld _ hk2, relabel_key_eq, sideCode_relabel, hRI.sideDual hkey']
      exact hsd
    · obtain ⟨mR, hmR⟩ : ∃ m, s.program = r.program ++ m := by
        obtain ⟨m, hm⟩ := hext; exact ⟨mws ++ mw ++ m, by rw [hm, hmw, hmws]; simp⟩
      rw [st.iwOld _ hk2, Record.sbRr_itemWord hI h ops hall, Record.zitems_itemWord hI.keysNodup hft z hzf]
      unfold crossWord
      rw [hmR, word_prefix _ _ _ hzl]
  -- the lengths of the programs
  obtain ⟨-, -, -, -, hn₀, -, -, -, hn₂, hF₂₀, -, hfl₂, -, -, -, -, -, -, -, -, -, -, E₂, E₃, -⟩ :=
    Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS
  obtain ⟨hn₀', -⟩ : (∀ h ∈ (r.sbScratch d).forms, h.node < (r.sbScratch d).exprs.length) ∧ True :=
    ⟨(Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS).1, trivial⟩
  have l₁ : (r.sbScratch d).program.length ≤ (r.sbPr₁ d ops).program.length :=
    (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀').ext.programLength_le
  have l₂ : (r.sbPr₁ d ops).program.length ≤ (r.sbPr₂ d ops).program.length :=
    (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) hn₀).ext.programLength_le
  have l₀ : (r.sbParts d).sL.2.length ≤ (r.sbScratch d).program.length := by
    show _ ≤ (r.sb d).program.length
    obtain ⟨mL, hmL⟩ := Record.sb_program_grow_sLL hI d
    obtain ⟨-, -, -, ⟨mI, hmI⟩⟩ := Record.sb_sLL_spec hI d
    rw [hmL, hmI, List.length_append, List.length_append]; omega
  have hwL : (pushAll ws c).2.length ≤ (r.sbParts d).sL.2.length := by
    have e := st.endProg; rw [hln] at e; rw [← e, hm₂, List.length_append]; omega
  obtain ⟨m₂F, hm₂F⟩ := E₂.program
  have hW : ∀ q, q < (pushAll ws c).2.length → (r.sbF d ops).program.word q = (r.sbPr₂ d ops).program.word q ∧
      q < (r.sbF d ops).program.length ∧ (r.sbPr₂ d ops).program.word q ≠ [] := by
    intro q hq
    have hq₂ : q < (r.sbPr₂ d ops).program.length := by omega
    have hwe : (r.sbF d ops).program.word q = (r.sbPr₂ d ops).program.word q := by
      rw [hm₂F]; exact word_prefix _ _ _ hq₂
    have hqF : q < (r.sbF d ops).program.length := by rw [hm₂F, List.length_append]; omega
    exact ⟨hwe, hqF, hwe ▸ hRF.wordsNonempty q hqF⟩
  -- the cups so far, and those of the tree
  set W := (r.sbPr₂ d ops).program with hWdef
  set pn := pushAllPieces ws c with hpn
  set pr := Record.sbCupsP 0 W Prev 0 (r.sbPr₂ d ops) with hpr
  have SP := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 0 W Prev 0 hn₂
  have KP := Record.FaceKeep.sbCupsP (Cat := Cat) (K := K) 0 W Prev 0 hn₂ (by omega)
  have hFpr : pr.Found 0 := KP.found hF₂₀
  have hfpr : 0 < pr.faces.length := by rw [SP.faces]; omega
  have hc'eq : Record.sbCupsP 0 W (Prev ++ pn) 0 (r.sbPr₂ d ops) =
      Record.sbCupsP 0 W pn (Prev.flatMap W.word).length pr := by
    rw [Record.sbCupsP_append, Nat.zero_add]
  have hcne : c ≠ [] := by intro e; rw [e] at hY; simp [pushAll] at hY
  have hsLL : (r.sbParts d).sLL.1 ≠ none := by
    intro hnone
    have hsLLd : (r.sbParts d).sLL = pushAll (r.sbParts d).sL.2
        (((r.sbParts d).sL.1.filterMap id).map fun p => (p, false)) := rfl
    rw [hsLLd] at hnone
    have h1 : (r.sbParts d).sL.1.filterMap id = [] := by
      simpa using pushAll_none_iff _ _ hnone
    have h2 := leftNodes_none (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I) h1
    have h3 := length_sbLeftPieces r d
    rw [h2, ← st.pieces, leftPieces_cons_left ws f fs hf] at h3
    simp only [List.length_append, List.length_nil, length_pushAllPieces] at h3
    exact hcne (List.length_eq_zero_iff.mp (by rw [hcdef]; omega))
  obtain ⟨P₃, hP₃⟩ := Option.ne_none_iff_exists'.mp hsLL
  have e3 : r.sbPr₃ d ops = Record.rotItems ops 0 [.node P₃ false]
      (Record.sbCupsP 0 W (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)) := by
    unfold Record.sbPr₃; rw [hP₃]; rfl
  rw [e3, ← st.pieces, leftPieces_cons_left ws f fs hf, ← List.append_assoc, Record.sbCupsP_append, hc'eq] at E₃
  have Spn := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 0 W pn (Prev.flatMap W.word).length SP.nodes
  have Srest := Record.FaceStepE.sbCupsP (Cat := Cat) (K := K) 0 W (leftPieces (pushAll ws c).2 fs)
    (0 + ((Prev ++ pn).flatMap W.word).length) Spn.nodes
  have hRext : (Record.sbCupsP 0 W pn (Prev.flatMap W.word).length pr).Extends (r.sbF d ops) :=
    Srest.ext.trans_mg ((Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 _ Srest.nodes).ext.trans_mg E₃)
  have hpos : (itemsWord (r.sbF d ops).program (fwdItems Prev)).length = (Prev.flatMap W.word).length := by
    rw [itemsWord_fwdItems']
    congr 1
    simp only [List.flatMap]
    congr 1
    exact List.map_congr_left fun q hq => (hW q (by have := st.prevLt q hq; omega)).1
  have hx : Record.ExpAt Cat K (r.sbF d ops) (pr.contentOf 0)
      (Cat.chainE (r.sbF d ops).program x₀ (Cat.cupDatas (r.sbF d ops).program ([], ta₁) Prev Prev.length))
      ((fwdItems Prev, dualRevItems Prev ++ ta₁).1 ++ (fwdItems Prev, dualRevItems Prev ++ ta₁).2) := by
    have := st.exp₁; rw [st.con₁] at this; simpa [List.append_assoc] using this
  have hne₁ : ∀ it ∈ (fwdItems Prev, dualRevItems Prev ++ ta₁).1, it.word (r.sbF d ops).program ≠ [] := by
    intro it hit
    simp only [fwdItems, List.mem_map] at hit
    obtain ⟨q, hq, rfl⟩ := hit
    have := st.prevLt q hq
    have hq' := hW q (by omega)
    show (r.sbF d ops).program.word q ≠ []
    rw [hq'.1]; exact hq'.2.2
  have hwpn : ∀ y ∈ pn, (r.sbF d ops).program.word y = W.word y ∧ y < (r.sbF d ops).program.length ∧
      W.word y ≠ [] := fun y hy => hW y (I.dLt y hy)
  rw [← hpos] at hRext
  have hXn := Record.sbCupsP_expAt (Cat := Cat) (K := K) hRF.typed pn (fwdItems Prev, dualRevItems Prev ++ ta₁)
    hne₁ SP.nodes hFpr hfpr hRext hwpn hx
  rw [hpos, ← hc'eq] at hXn
  set c' := (Record.sbCupsP 0 W (Prev ++ pn) 0 (r.sbPr₂ d ops)).contentOf 0 with hc'
  -- the items of the tree, with the entries of its contour
  have hzl : f.2.zitems.length = c.length := by rw [hcdef, ← RTree.zitems_snd, List.length_map]
  have hMvl : (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).length = c.length := by
    rw [List.length_map, ← RTree.zitems_fst, List.length_map, hzl]
  have hpnl : pn.length = c.length := length_pushAllPieces ws c
  have hZ : ∀ j (hj : j < c.length),
      (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)))[j]'(by rw [hMvl]; exact hj) = (relabel r.sbKeyBound (r.sbRrKeys d)) (f.2.zitems[j]'(by rw [hzl]; exact hj)).1 ∧
      c.getD j (0, false) = (f.2.zitems[j]'(by rw [hzl]; exact hj)).2 := by
    intro j hj
    refine ⟨?_, ?_⟩
    · rw [List.getElem_map]
      congr 1
      rw [List.getElem_of_eq (RTree.zitems_fst f.2).symm, List.getElem_map]
    · rw [List.getD_eq_getElem _ _ hj, List.getElem_of_eq (RTree.zitems_snd f.2).symm, List.getElem_map]
  have hMvmem : ∀ it ∈ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)), ∃ z ∈ f.2.zitems, it = (relabel r.sbKeyBound (r.sbRrKeys d)) z.1 := by
    intro it hit
    rw [← RTree.zitems_fst, List.map_map] at hit
    obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hit
    exact ⟨z, hzm, rfl⟩
  have hcz : ∀ z ∈ f.2.zitems, z.2 ∈ c := fun z hzm => by
    rw [hcdef, ← RTree.zitems_snd]; exact List.mem_map_of_mem hzm
  -- the words of the moved items
  obtain ⟨hpw, -⟩ := flatMap_word_of_forall₂ (pushAllPieces_forall₂ st.wsB c hlb hext)
  have hMvw : (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord = itemsString s.program c := by
    rw [← RTree.zitems_fst, List.map_map, List.flatMap_map, hcdef, ← RTree.zitems_snd]
    unfold itemsString
    rw [List.flatMap_map]
    exact List.flatMap_congr fun z hzm => (hz z hzm).2.2.2.2.2
  have hpnw : itemsWord s.program (fwdItems pn) = (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord := by
    rw [itemsWord_fwdItems', hMvw, ← hpw]; simp [List.flatMap]; rfl
  have hYw : s.program.word Y = (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord := by
    obtain ⟨m, hm⟩ := hext
    have hYl : Y < (pushAll ws c).2.length := hacc Y hY
    have h1 : (pushAll ws c).2.word Y = itemsString ws c := by rw [← hwY, hY]; rfl
    have h2 : itemsString ws c = itemsString s.program c := by
      unfold itemsString
      refine List.flatMap_congr fun x hx => ?_
      unfold crossWord
      rw [hm, hmw, List.append_assoc, word_prefix _ _ _ (hlb x hx)]
    calc s.program.word Y = (pushAll ws c).2.word Y := by rw [hm]; exact word_prefix _ _ _ hYl
      _ = itemsString ws c := h1
      _ = itemsString s.program c := h2
      _ = _ := hMvw.symm
  -- the hypotheses of the placed cup
  have hfa : r.sbI₁ d < s.faces.length := by rw [st.flen]; exact hFS.i₁_lt
  have hfW : r.sbI₂ d < s.faces.length := by rw [st.flen]; exact hFS.i₂_lt
  have keysEq : (Record.crossingInvs s).map Prod.fst = (Record.crossingItems s).map Prod.fst := by
    unfold Record.crossingInvs Record.crossingItems
    rw [List.map_flatMap, List.map_flatMap]
    congr 1; funext t; exact RTree.crossingsKI_map_fst t
  have Hy : Record.CupWrapHyps Cat K s (r.sbI₁ d) (r.sbI₂ d) A₁ B₁ N₂ (f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)))
      ((stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d))) c' (2 * r.sbKeyBound + 1 + k) Y (fwdItems Prev, dualRevItems Prev ++ ta₁) pn
      (strDelay ws.length (pushAll ws c).2.length s.program.length) := by
    refine Record.cupString_hyps (lo := ws.length) (hi := (pushAll ws c).2.length) (w' := (pushAll ws c).2)
      (ws₀ := ws) st.wf hF hFS.ne hfa hfW st.rd₁ ?_ ?_ st.slotsA ?_
      (fun q hm => absurd (st.keysC _ hm) (lt_irrefl _))
      (fun q e hm => by have := st.keysR _ hm; simp only at this; omega)
      (fun it hit => (st.keysI it hit).ne) ?_ hext rfl hlohi I (by rw [hpnl, hMvl]) ?_ ?_ ?_ ?_
      st.key ?_ ?_ ?_ st.crN (fun x hx => by have := st.rdN x hx; omega) rfl ?_
    · rw [st.rd₂]; simp [stretchItemsOf, List.flatMap_cons, List.append_assoc]
    · rw [exprLegs_congr hp he, st.exp₁.2]; simp
    · rw [nodeTagged_congr hp he, hp, nodeTagged_eq_of_plusAt hXn.1, nodeTagged_eq_of_plusAt st.exp₁.1]
    · intro hm
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hm
      have hx' : x.1 ∈ (Record.crossingItems s).map Prod.fst := by rw [← keysEq]; exact List.mem_map_of_mem hx
      obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hx'
      have := st.keysC y hy
      omega
    · intro j hj
      have hjl : j < c.length := by rw [← hMvl]; exact hj
      obtain ⟨e₁, e₂⟩ := hZ j hjl
      have hzm : f.2.zitems[j]'(by rw [hzl]; exact hjl) ∈ f.2.zitems := List.getElem_mem _
      obtain ⟨hnode, -, hsd, -, -, -⟩ := hz _ hzm
      have hzl' := hlb _ (hcz _ hzm)
      obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
      rw [e₂] at hsf hstr
      have hpj : j < pn.length := by rw [hpnl]; exact hjl
      have epn : pn[j]'hpj = pn.getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
      simp only [e₁, epn, relabel_node, hsd, hnode]
      cases hb : (f.2.zitems[j]'(by rw [hzl]; exact hjl)).2.2 with
      | false => exact .inl ⟨hsf hb, rfl⟩
      | true =>
        obtain ⟨h₁, h₂, h₃⟩ := hstr hb
        obtain ⟨m, hm⟩ := hext
        refine .inr ⟨by omega, by rw [hm, List.length_append]; omega, ?_, rfl⟩
        rw [getD_of_ext' hm h₂]; exact h₃
    · intro j hj hne
      have hjl : j < c.length := by rw [← hMvl]; exact hj
      obtain ⟨e₁, e₂⟩ := hZ j hjl
      have hzm : f.2.zitems[j]'(by rw [hzl]; exact hjl) ∈ f.2.zitems := List.getElem_mem _
      obtain ⟨hnode, -, -, -, -, -⟩ := hz _ hzm
      obtain ⟨hsf, hstr, -, -⟩ := hspec j hjl
      rw [e₂] at hsf hstr
      have hpj : j < pn.length := by rw [hpnl]; exact hjl
      have epn : pn[j]'hpj = pn.getD j 0 := (List.getD_eq_getElem _ _ hpj).symm
      simp only [e₁, epn, relabel_node, hnode] at hne ⊢
      cases hb : (f.2.zitems[j]'(by rw [hzl]; exact hjl)).2.2 with
      | false => exact absurd (hsf hb) hne
      | true => obtain ⟨h₁, h₂, -⟩ := hstr hb; exact ⟨h₁, h₂⟩
    · intro it hit
      obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
      rw [relabel_node, (hz z hzm).1]
      exact hlb _ (hcz z hzm)
    · intro it hit
      obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
      obtain ⟨-, hkz, -, hcz', hrz, -⟩ := hz z hzm
      refine ⟨fun b hb => ?_, fun hb => ?_⟩
      · obtain ⟨b', hb'⟩ := relabel_side_some _ _ z.1 hb
        rw [relabel_key_eq, relabel_node]
        exact st.crossOld _ (hRI.cross_of (hcz' b' hb'))
      · obtain ⟨e, he'⟩ := hrz ((relabel_side_none _ _ z.1).mp hb)
        refine ⟨e, ?_⟩
        rw [relabel_key_eq, relabel_node, st.readEq]
        exact hRI.read_of he'
    · intro q hq
      rcases pushAll_reach_back st.wsB c hlb hext Y hY hq with h' | ⟨x, hx, hr⟩
      · exact .inl h'
      · rw [hcdef, ← RTree.zitems_snd] at hx
        obtain ⟨z, hzm, rfl⟩ := List.mem_map.mp hx
        refine .inr ⟨(relabel r.sbKeyBound (r.sbRrKeys d)) z.1, ?_, ?_⟩
        · rw [← RTree.zitems_fst, List.map_map]; exact List.mem_map_of_mem hzm
        · rw [relabel_node, (hz z hzm).1]; exact hr
    · intro q h₁ h₂ c₀ o
      obtain ⟨m, hm⟩ := hext
      rw [getD_of_ext' hm h₂]
      exact pushAll_noLetterS ws c q h₁ h₂ c₀ o
    · exact fun q h₁ h₂ hpos Bk => st.noOcc q h₁ (by rw [← hp]; omega) hpos Bk
    · intro it hit
      rcases List.mem_append.mp hit with hit | hit
      · simp only [fwdItems, List.mem_map] at hit
        obtain ⟨q, hq, rfl⟩ := hit
        exact st.prevLt q hq
      · rcases List.mem_append.mp hit with hit | hit
        · simp only [dualRevItems, List.mem_map, List.mem_reverse] at hit
          obtain ⟨q, hq, rfl⟩ := hit
          exact st.prevLt q hq
        · rw [hmws]; exact (st.ta₁In it hit).append _
  -- the step
  obtain ⟨H, Cc⟩ := Record.cupWrap_data st.wf hK hWLs hOWs Hy
  have hL := Record.cupWrap_link st.wf hK hWLs hOWs Hy
  have hlegs' : s.exprLegs K c' = some ([], (fwdItems Prev, dualRevItems Prev ++ ta₁).1 ++ fwdItems pn ++
      dualRevItems pn ++ (fwdItems Prev, dualRevItems Prev ++ ta₁).2) := by
    rw [exprLegs_congr hp he]; exact hXn.2
  have F₃ := Record.cupWrap_facts st.wf hK hWLs hOWs Hy hlegs' st.wordsA st.wordsB hpnw hYw
  set s₃ := s.cupWrap (r.sbI₁ d) (r.sbI₂ d) (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ [⟨(2 * r.sbKeyBound + 1 + k), some false, Y⟩] ++ B₁)
    (N₂ ++ [⟨(2 * r.sbKeyBound + 1 + k), some true, Y⟩] ++ (stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d))) c' (2 * r.sbKeyBound + 1 + k) Y with hs₃
  have hno₃ : Record.NoOcc Cat K s₃ (pushAll ws c).2.length (r.sbF d ops).program.length :=
    Record.NoOcc.cupSub H Cc (le_of_eq (by rw [hp]))
      (fun q h₁ h₂ => strDelay_out (by rw [hp]; exact h₂) (fun hm => by omega))
      (fun q h₁ h₂ hpos Bk => st.noOcc q (by omega) h₂ hpos Bk)
  have hallK : ∀ it ∈ s.allItems, it.key ≠ (2 * r.sbKeyBound + 1 + k) := fun it hit => (st.keysI it hit).ne
  have hreadA : ∀ it ∈ A₁ ++ B₁, it ∈ s.allItems := by
    intro it hit
    rw [← st.rd₁] at hit
    unfold Record.allItems
    exact List.mem_flatMap.mpr ⟨_, by rw [List.getD_eq_getElem _ _ hfa]; exact List.getElem_mem _,
      (faceReading_mem_iff _ _).mp hit⟩
  have hMvK : ∀ it ∈ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)), it.key < 2 * r.sbKeyBound := by
    intro it hit
    obtain ⟨z, hzm, rfl⟩ := hMvmem it hit
    rw [relabel_key_eq]; exact hkB _ (hz z hzm).2.1
  have hiw₃ : ∀ it : RItem, it.key ≠ (2 * r.sbKeyBound + 1 + k) → s₃.itemWord it = s.itemWord it :=
    fun it h' => cupWrap_itemWord_ne s _ _ _ _ _ _ _ h'
  have hinv₃ : ∀ t ∈ s.rtrees, RTree.invOf (2 * r.sbKeyBound + 1 + k) t = none := by
    intro t ht
    cases hio : RTree.invOf (2 * r.sbKeyBound + 1 + k) t with
    | none => rfl
    | some v =>
      exfalso
      have hk : (2 * r.sbKeyBound + 1 + k) ∈ t.crossingKeys := RTree.invOf_some_mem _ _ hio
      rw [← RTree.crossingKeys_map] at hk
      obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hk
      have hxs : x ∈ Record.crossingItems s := List.mem_flatMap.mpr ⟨t, ht, hx⟩
      have := st.keysC x hxs
      omega
  have hK₀w : s₃.itemWord ⟨(2 * r.sbKeyBound + 1 + k), some false, Y⟩ = WordNode.dualWord (s.program.word Y) := by
    unfold Record.itemWord
    rw [cupWrap_invOf_self s _ _ _ _ _ _ _ hinv₃]
    rfl
  have hNs : r.program.length ≤ s.program.length := by rw [hp]; exact sbF_len_ge (Cat := Cat) ops hI hfs hFS
  have hrws : r.program.length ≤ ws.length := by
    obtain ⟨m', hm'⟩ := st.wsExt; have := congrArg List.length hm'; rw [List.length_append] at this; omega
  refine ⟨s₃, hL, fun hrw => Record.OldOccs.of_back (hL.plusRunInvW hrw) hNs
    (Record.cupWrap_oldOccBack st.wf hK hWLs hOWs Hy hrw (N := r.program.length)
      (fun q hq => strDelay_out (by omega) (fun hm => by omega))).1, ?_⟩
  have hrW' : Record.faceReading (s.faces.getD (r.sbI₂ d) ([], [], 0)) =
      N₂ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
    rw [st.rd₂]; simp [stretchItemsOf, List.flatMap_cons, List.append_assoc]
  have hB₁ : B₁.flatMap s₃.itemWord = B₁.flatMap s.itemWord :=
    List.flatMap_congr fun it hit => hiw₃ it (hallK it (hreadA it (List.mem_append_right _ hit)))
  have hback : ∀ {κ q : ℕ}, ((κ, q) ∈ Record.crossingItems s₃ ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s₃) →
      (κ = (2 * r.sbKeyBound + 1 + k) ∧ q = Y) ∨ ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) := by
    intro κ q hq
    rcases hq with hq | ⟨e, hq⟩
    · rcases (cupWrap_cross s _ _ _ _ _ _ _ _).mp hq with e' | hq'
      · simp only [Prod.mk.injEq] at e'; exact .inl e'
      · exact .inr (.inl hq')
    · rw [hs₃, cupWrap_reads] at hq; exact .inr (.inr ⟨e, hq⟩)
  refine
    { wf := F₃
      shape := by rw [hs₃]; unfold Record.cupWrap; rw [st.shape]
      vtrees := by show s.vertexTrees ++ _ = _; rw [st.vtrees, List.append_assoc]
      flen := by rw [hs₃, cupWrap_faces_length s _ _ _ _ _ _ _ hfa hfW, st.flen]
      ext := ⟨more, hmore⟩
      endProg := by have e := st.endProg; rw [hln] at e; exact e
      wsExt := ⟨mws ++ mw, by rw [hmw, hmws, List.append_assoc]⟩
      wsB := hBw'
      noOcc := hno₃
      rd₁ := by rw [hs₃, cupWrap_getD_A s _ _ _ _ _ _ _ hFS.ne hfa, faceReading_single]; simp
      rd₂ := by rw [hs₃, cupWrap_getD_W s _ _ _ _ _ _ _ hfa hfW, faceReading_single]
      con₁ := cupWrap_content_A s _ _ _ _ _ _ _ hFS.ne hfa
      con₂ := by rw [hs₃, cupWrap_content_W s _ _ _ _ _ _ _ hfa hfW]; exact st.con₂
      exp₁ := ?_
      slotsA := ?_
      wordsA := ?_
      wordsB := ?_
      prevLt := fun q hq => by
        rcases List.mem_append.mp hq with h' | h'
        · have := st.prevLt q h'; omega
        · have := I.dLt q h'; simpa using this
      ta₁In := st.ta₁In
      pieces := by rw [List.append_assoc, ← leftPieces_cons_left ws f fs hf]; exact st.pieces
      keysI := fun it hit => by
        have hp' := (Record.cupWrap_allItems (K₀ := (2 * r.sbKeyBound + 1 + k)) (Y := Y) (c' := c') hFS.ne hfa hfW st.rd₁ hrW').subset hit
        rcases List.mem_append.mp hp' with h' | h'
        · have := st.keysI it h'; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
          rcases h' with rfl | rfl <;> (simp only; omega)
      keysC := fun x hx => by
        rcases (cupWrap_cross s _ _ _ _ _ _ _ x).mp hx with rfl | h'
        · simp only; omega
        · have := st.keysC x h'; omega
      keysR := fun x hx => by rw [hs₃, cupWrap_reads] at hx; exact st.keysR x hx
      key := fun {κ q q'} h₁ h₂ => by
        rcases hback h₁ with ⟨e₁, rfl⟩ | h₁' <;> rcases hback h₂ with ⟨e₂, rfl⟩ | h₂'
        · rfl
        · exfalso
          subst e₁
          rcases h₂' with h₂' | ⟨e, h₂'⟩
          · have := st.keysC _ h₂'; simp only at this; omega
          · have := st.keysR _ h₂'; simp only at this; omega
        · exfalso
          subst e₂
          rcases h₁' with h₁' | ⟨e, h₁'⟩
          · have := st.keysC _ h₁'; simp only at this; omega
          · have := st.keysR _ h₁'; simp only at this; omega
        · exact st.key h₁' h₂'
      crN := fun x hx => by
        rcases (cupWrap_cross s _ _ _ _ _ _ _ x).mp hx with rfl | h'
        · exact hacc Y hY
        · have := st.crN x h'; omega
      rdN := fun x hx => by rw [hs₃, cupWrap_reads] at hx; exact st.rdN x hx
      crossOld := fun x hx => (cupWrap_cross s _ _ _ _ _ _ _ x).mpr (.inr (st.crossOld x hx))
      readEq := by rw [hs₃, cupWrap_reads]; exact st.readEq
      sdOld := fun κ hκ c₀ => by
        rw [hs₃, cupWrap_sideDual_ne s _ _ _ _ _ _ _ (by omega) c₀]; exact st.sdOld κ hκ c₀
      iwOld := fun it hit => by rw [hiw₃ it (by omega)]; exact st.iwOld it hit
      fsSub := fun g hg => st.fsSub g (List.mem_cons_of_mem _ hg)
      others := fun g h₁ h₂ => by rw [hs₃, cupWrap_getD_O s _ _ _ _ _ _ _ h₁ h₂]; exact st.others g h₁ h₂
      darts₁ := by rw [hs₃, cupWrap_getD_A s _ _ _ _ _ _ _ hFS.ne hfa]; exact st.darts₁
      darts₂ := by rw [hs₃, cupWrap_getD_W s _ _ _ _ _ _ _ hfa hfW]; exact st.darts₂ }
  · rw [cupWrap_content_A s _ _ _ _ _ _ _ hFS.ne hfa, List.length_append,
      cupDatas_append (Cat := Cat) _ _ Prev pn pn.length le_rfl, chainE_append,
      cupDatas_prefix (Cat := Cat) _ _ Prev pn Prev.length le_rfl, fwdItems_append, dualRevItems_append]
    simpa [List.append_assoc] using hXn
  · show Cat.pLen s.program (Cat.ports s.program (fwdItems (Prev ++ pn))) =
      (Record.itemSlots Cat s (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)))).length
    have e1 : Cat.ports s.program (fwdItems Prev ++ fwdItems pn) =
        Cat.ports s.program (fwdItems Prev) ++ Cat.ports s.program (fwdItems pn) := by simp [PlusCatalogue.ports]
    have e2 : ∀ a b : List (ℕ × Bool), Cat.pLen s.program (a ++ b) = Cat.pLen s.program a + Cat.pLen s.program b := by
      intro a b; simp [PlusCatalogue.pLen]
    rw [fwdItems_append, e1, e2, st.slotsA, ← Hy.hLY, ← Hy.hLM]
    simp [Record.itemSlots, List.flatMap_append]
  · have e : (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s₃.itemWord = (A₁ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))).flatMap s.itemWord :=
      List.flatMap_congr fun it hit => hiw₃ it (by
        rcases List.mem_append.mp hit with h' | h'
        · exact hallK it (hreadA it (List.mem_append_left _ h'))
        · have := hMvK it h'; omega)
    show itemsWord s.program (fwdItems (Prev ++ pn)) = _
    rw [e, List.flatMap_append, ← st.wordsA, ← hpnw, fwdItems_append]
    simp [itemsWord]
  · show itemsWord s.program (dualRevItems (Prev ++ pn) ++ ta₁) = _
    calc itemsWord s.program (dualRevItems (Prev ++ pn) ++ ta₁) =
        itemsWord s.program (dualRevItems pn) ++ itemsWord s.program (dualRevItems Prev ++ ta₁) := by
          rw [dualRevItems_append, List.append_assoc]; simp [itemsWord]
      _ = WordNode.dualWord (s.program.word Y) ++ B₁.flatMap s.itemWord := by
          rw [itemsWord_dualRevItems', hpnw, ← hYw, st.wordsB]
      _ = _ := by rw [List.flatMap_cons, hK₀w, hB₁]

/-- **The cups of all the trees still to come** keep the runs of the diagram: a row of operations to the record
after the last tree. -/
theorem Record.LeftState.run_occs (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hF : Cat.FlatCat) (hK : K.DetachedLocal) (hRF : RunInv K (r.sbF d ops))
    (hWL : Cat.WordsListed (r.sbF d ops).program) (hOW : Cat.OldWords (r.sbF d ops).program)
    {ta₁ : List Item} {x₀ : CExpr P.R.signature} :
    ∀ (fs : List (Bool × RTree)) (ws : WordProgram) (k : ℕ) (Prev : List ℕ) (A₁ B₁ N₂ : List RItem)
      (CrD : List (ℕ × RTree)) (s : Record),
    Record.LeftState Cat r d ops ta₁ x₀ s fs ws k Prev A₁ B₁ N₂ CrD →
    ∃ rs : List Record, List.IsChain (Record.RunLink Cat K) (s :: rs) ∧
      (PlusRunInvW Cat K s → Record.OldOccs Cat K r.program.length s (rs.getLastD s)) ∧
      Record.LeftState Cat r d ops ta₁ x₀ (rs.getLastD s) [] (leftNodes ws fs).2
        (k + (leftNodes ws fs).1.length) (Prev ++ leftPieces ws fs)
        (A₁ ++ ((fs.filter fun f => !f.1).flatMap fun f => f.2.ritems).map (relabel r.sbKeyBound (r.sbRrKeys d)))
        (farCup fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length) (leftNodes ws fs).1 ++ B₁)
        (N₂ ++ nearCup (relabel r.sbKeyBound (r.sbRrKeys d)) fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length)
          (leftNodes ws fs).1)
        (CrD ++ crossCup fs (leftKeysAt (2 * r.sbKeyBound + 1 + k) (leftNodes ws fs).1.length)
          (leftNodes ws fs).1)
  | [], ws, k, Prev, A₁, B₁, N₂, CrD, s, st => by
    refine ⟨[], .singleton s, fun _ => Record.OldOccs.refl _ _, ?_⟩
    simpa [leftNodes, leftPieces, farCup, nearCup, crossCup] using st
  | f :: fs, ws, k, Prev, A₁, B₁, N₂, CrD, s, st => by
    by_cases hf : f.1 = true
    · obtain ⟨rs, hch, hoc, stf⟩ := Record.LeftState.run_occs hI h hR hfs hFS hF hK hRF hWL hOW fs ws k Prev A₁ B₁
        (N₂ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))) CrD s (st.shaded ops hf)
      refine ⟨rs, hch, hoc, ?_⟩
      have hln : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
      rw [hln, leftPieces_cons_shaded ws f fs hf]
      simpa [farCup, nearCup, crossCup, hf, List.append_assoc] using stf
    · have hf' : f.1 = false := by simpa using hf
      have hln : leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 ::
          (leftNodes (pushAll ws f.2.contour).2 fs).1, (leftNodes (pushAll ws f.2.contour).2 fs).2) := by
        simp only [leftNodes, hf', Bool.false_eq_true, ↓reduceIte]; rfl
      cases hY : (pushAll ws f.2.contour).1 with
      | none =>
        have hws : (pushAll ws f.2.contour).2 = ws := by rw [pushAll_none_iff ws _ hY]; rfl
        obtain ⟨rs, hch, hoc, stf⟩ := Record.LeftState.run_occs hI h hR hfs hFS hF hK hRF hWL hOW fs ws (k + 1) Prev A₁ B₁
          N₂ CrD s (st.empty ops hf' hY)
        refine ⟨rs, hch, hoc, ?_⟩
        have hc : f.2.contour = [] := pushAll_none_iff ws _ hY
        have hri : f.2.ritems = [] := by
          have h1 := RTree.zitems_fst f.2
          have h2 := RTree.zitems_snd f.2
          rw [hc] at h2
          have : f.2.zitems = [] := List.map_eq_nil_iff.mp h2
          rw [this] at h1; exact h1.symm
        rw [hln, hY, leftPieces_cons_left ws f fs hf', hws, hc]
        simp only [List.length_cons, leftKeysAt_succ]
        simpa [farCup, nearCup, crossCup, hf', hri, pushAllPieces, Nat.add_assoc, Nat.add_comm 1] using stf
      | some Y =>
        obtain ⟨s₃, hL, hoc₃, st₃⟩ := st.cup_occs ops hI h hR hfs hFS hF hK hRF hWL hOW hf' hY
        obtain ⟨rs, hch, hoc, stf⟩ := Record.LeftState.run_occs hI h hR hfs hFS hF hK hRF hWL hOW fs _ (k + 1) _ _ _ _ _ s₃ st₃
        refine ⟨s₃ :: rs, .cons_cons hL hch, fun hrw => by
          rw [List.getLastD_cons]; exact (hoc₃ hrw).trans (hoc (hL.plusRunInvW hrw)), ?_⟩
        rw [List.getLastD_cons, hln, hY, leftPieces_cons_left ws f fs hf']
        simp only [List.length_cons, leftKeysAt_succ]
        simpa [farCup, nearCup, crossCup, hf', List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using stf

set_option maxHeartbeats 1000000 in
/-- **From the start of the row to the cups of the trees of the left side**: the rotations of the pipeline and the
cup of the string of `I` keep the runs of the diagram, and end at a record from which the cups of the trees of the
left side start. -/
theorem Record.sbLeft_start_occs (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hF : Cat.FlatCat)
    (hRF : RunInv K (r.sbF d ops)) (hcovF : Record.Covered Cat K (r.sbF d ops)) (hP : PlusInv Cat K r)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (F : Record.WrapFacts Cat K (r.sbRrE d ops)) :
    ∃ (rs : List Record) (ta₁ : List Item) (x₀ : CExpr P.R.signature),
      List.IsChain (Record.RunLink Cat K) (r.sbRrE d ops :: rs) ∧
      (PlusRunInvW Cat K (r.sbRrE d ops) →
        Record.OldOccs Cat K r.program.length (r.sbRrE d ops) (rs.getLastD (r.sbRrE d ops))) ∧
      Record.LeftState Cat r d ops ta₁ x₀ (rs.getLastD (r.sbRrE d ops)) (r.sbJI d) (r.sbParts d).sI.2 0 [] []
        ((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)
        (r.sbSide2b d false ++ (r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) (r.sbSideCross d) := by
  set Q : Record → Prop := fun s => s = { r.sbRrE d ops with faces := s.faces } ∧
    Record.NoOcc Cat K s r.program.length (r.sbF d ops).program.length ∧
    Record.OldOccs Cat K r.program.length (r.sbRrE d ops) s with hQd
  have hQ : ∀ {s V : Record} {fi : ℕ} {Y C : List (ℕ × Bool)}, Record.RotContent Cat K s V fi Y C →
      V = { s with faces := V.faces } → Q s → Q V := by
    rintro s V fi Y C hrc hV ⟨hs, hn, ho⟩
    have hsl : r.program.length ≤ s.program.length := by
      rw [hs]; exact sbF_len_ge (Cat := Cat) ops hI hfs hFS
    refine ⟨?_, Record.NoOcc.rot hrc (le_of_eq (by rw [hs]; rfl)) hn, ho.trans (hrc.oldOccs hsl)⟩
    have e : V = { { r.sbRrE d ops with faces := s.faces } with faces := V.faces } := by rw [← hs]; exact hV
    rw [e]
  have hQs : Q (r.sbRrE d ops) := ⟨rfl, Record.sbRrE_noOcc ops hI h hFS hCat hNew hK hF hRF hP hfs,
    Record.OldOccs.refl _ _⟩
  obtain ⟨rs, hch, F₂, hr₁, hr₂, hc₁, hc₂, hp, he, hv, hs, hl, ho, ⟨hsh, hno, hoc₂⟩, ta₁, ta₂, htr₁, htr₂, hin₁, hin₂,
    hkeys, hdarts⟩ := Record.sbRot_facts (Cat := Cat) ops Q hQ hI h hfs hFS hK hWL hOW F hQs
  set s₂ := rs.getLastD (r.sbRrE d ops) with hs₂
  obtain ⟨tk₁, tk₂, tkey, tcN, trN, tcr, trd, tsd, tiw⟩ := Record.sbRr_treeFacts ops hI h hp hv hs
  have hRI := Record.sbRr_rerootItems hI h ops
  obtain ⟨⟨mr, hmr⟩, -, hPI⟩ := Record.sb_sI_spec hI d
  have hloI : r.program.length ≤ (r.sbParts d).sI.2.length := by rw [hmr, List.length_append]; omega
  have hlenE : (r.sbRrE d ops).faces.length = r.faces.length := by rw [Record.sbRrE_faces, List.length_map]
  have hsh' : s₂ = { r.sbRrE d ops with vertexTrees := s₂.vertexTrees, faces := s₂.faces } := by
    rw [hv]; exact hsh
  have hd : ∀ f, f < r.faces.length → (s₂.faces.getD f ([], [], 0)).1 = (r.faces.getD f ([], [], 0)).1 := by
    intro f hf; rw [hdarts, Record.sbRrE_getD ops hf]
  have hRot₂ := Record.sbRot₂_split hI hFS hR.2
  have hRot₁ := Record.sbRot₁_split hI hFS hR.1
  have hJI : stretchItemsOf (r.sbJI d) = stretchItemsOf (r.sbParts d).J ++ stretchItemsOf (r.sbParts d).I := by
    simp [stretchItemsOf, List.flatMap_append]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc₃, -, -, -, -, -, -, -, -⟩ :=
    Record.sbPipe_stages (Cat := Cat) ops hI hfs hFS
  have hall₂ : ∀ it ∈ s₂.allItems, it.key < 2 * r.sbKeyBound := hkeys
  cases hsI : (r.sbParts d).sI.1 with
  | none =>
    have hIe : stretchItemsOf (r.sbParts d).I = [] := by
      have hc : stretchContour (r.sbParts d).I = [] := pushAll_none_iff r.program _ hsI
      have := length_stretchItemsOf (r.sbParts d).I
      rw [hc] at this
      exact List.length_eq_zero_iff.mp this
    have hside : ∀ c, r.sbSide2b d c = [] := fun c => by unfold Record.sbSide2b; rw [hsI]
    have hcross : r.sbSideCross d = [] := by unfold Record.sbSideCross; rw [hsI]
    have e4 : r.sbPr₄ d ops = r.sbPr₃ d ops := by unfold Record.sbPr₄; rw [hsI]; rfl
    obtain ⟨x₀, st⟩ := Record.LeftState.init (B₁ := (r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)
      (N₂ := r.sbSide2b d false ++ (r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (CrD := r.sbSideCross d) ops hI hfs hFS hRF hcovF (hWL _) (hOW _) F₂ hsh'
      (by rw [hcross, List.append_nil]; exact hv) (by rw [hl])
      (fun q h₁ h₂ hpos B => hno q (by omega) h₂ hpos B)
      (by rw [hr₁, hRot₁, hIe, hside]; simp)
      (by rw [hr₂, hRot₂, hJI, hIe, hside]; simp)
      hc₁ (by rw [hc₂, e4, hc₃]) htr₁.legs
      (by rw [htr₁.words, hRot₁, hIe, hside]; simp) hin₁
      (fun it hit => by have := hall₂ it hit; omega) (fun x hx => by have := tk₁ x hx; omega) tk₂ tkey
      (fun x hx => by have := tcN x hx; omega) trN (fun x hx => by rw [tcr]; exact hx) trd
      (fun κ _ c => by rw [tsd]) (fun it _ => by rw [tiw]) ho (hd _ hFS.i₁_lt) (hd _ hFS.i₂_lt)
    exact ⟨rs, ta₁, x₀, hch, fun _ => hoc₂, st⟩
  | some p =>
    obtain ⟨s₄, hch₄, hoc₄, F₄, hno₄, hp₄, he₄, hvt₄, hst₄, hl₄, hr₂₄, hc₂₄, hr₁₄, hc₁₄, hoth₄, hsh₄, hd₄⟩ :=
      Record.sbWrapI_step_occs ops hI h hR hfs hFS hF hK hRF hcovF (hWL _) (hOW _) F₂ hp he hv hs hall₂ htr₁ htr₂ hin₂ hc₂
        hno hsI
    set s₃ := s₂.cupWrap (r.sbI₂ d) (r.sbI₁ d) ([] ++ ((stretchItemsOf (r.sbParts d).I).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ [⟨2 * r.sbKeyBound, some false, p⟩] ++ (((r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ (r.sbZ₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ (r.sbRot₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))))
      (((r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d))) ++ [⟨2 * r.sbKeyBound, some true, p⟩] ++ []) ((Record.sbCupsP 1 (r.sbPr₃ d ops).program (r.sbIPieces d) 0 (r.sbPr₃ d ops)).contentOf 1) (2 * r.sbKeyBound) p with hs₃
    obtain ⟨hchain, hlast⟩ := links_append hch hch₄
    have hlast' : (rs ++ [s₃, s₄]).getLastD (r.sbRrE d ops) = s₄ := by rw [hlast]; rfl
    have htr43 : s₄.trees = s₃.trees := by
      unfold Record.trees; rw [hvt₄, hst₄]; rfl
    have hcr₄ : ∀ x, x ∈ Record.crossingItems s₄ ↔ x = (2 * r.sbKeyBound, p) ∨ x ∈ Record.crossingItems s₂ := by
      intro x
      have e : Record.crossingItems s₄ = Record.crossingItems s₃ := by unfold Record.crossingItems; rw [htr43]
      rw [e, hs₃, cupWrap_cross]
    have hrd₄ : Record.readoutItems s₄ = Record.readoutItems s₂ := by
      have e : Record.readoutItems s₄ = Record.readoutItems s₃ := by unfold Record.readoutItems; rw [htr43]
      rw [e, hs₃, cupWrap_reads]
    have hinv₄ : Record.crossingInvs s₄ = Record.crossingInvs s₃ := by unfold Record.crossingInvs; rw [htr43]
    have hiw₄ : s₄.itemWord = s₃.itemWord := Record.itemWord_congr_trees (s := s₃) (s' := s₄) hp₄ hvt₄ hst₄
    have hiwN : ∀ it : RItem, it.key ≠ 2 * r.sbKeyBound → s₄.itemWord it = s₂.itemWord it := fun it h' => by
      rw [hiw₄]; exact cupWrap_itemWord_ne s₂ _ _ _ _ _ _ _ h'
    have hinv₃ : ∀ t ∈ s₂.rtrees, RTree.invOf (2 * r.sbKeyBound) t = none := by
      intro t ht
      cases hio : RTree.invOf (2 * r.sbKeyBound) t with
      | none => rfl
      | some v =>
        exfalso
        have hk : 2 * r.sbKeyBound ∈ t.crossingKeys := RTree.invOf_some_mem _ _ hio
        rw [← RTree.crossingKeys_map] at hk
        obtain ⟨x, hx, hx1⟩ := List.mem_map.mp hk
        have := tk₁ x (List.mem_flatMap.mpr ⟨t, ht, hx⟩)
        omega
    have hw2b : s₄.itemWord ⟨2 * r.sbKeyBound, some true, p⟩ = s₂.program.word p := by
      rw [hiw₄]
      unfold Record.itemWord
      rw [cupWrap_invOf_self s₂ _ _ _ _ _ _ _ hinv₃]
      rfl
    obtain ⟨hYw, -⟩ := Record.sbI_words ops hI h hR hFS hp hv hs hsI
    have hold₂ : ∀ it ∈ r.allItems, ((relabel r.sbKeyBound (r.sbRrKeys d)) it).key ≠ 2 * r.sbKeyBound := fun it hit =>
      (relabel_key_lt (key_lt_of_allItems' hit)).ne
    have hm₁ : ∀ it ∈ r.sbY₁ d ++ r.sbRot₁ d, it ∈ r.allItems := by
      have e : Record.faceReading (r.faces.getD (r.sbI₁ d) ([], [], 0)) = r.sbRot₁ d ++ r.sbY₁ d :=
        Record.faceReading_rot_split (hI.facesNodup.2.2 _ (sbF₁_mem hFS)) hFS.q_mem
          (stretchItemsOf (r.sbParts d).I).length
      intro it hit
      refine List.mem_flatMap.mpr ⟨_, sbF₁_mem hFS, (faceReading_mem_iff _ _).mp ?_⟩
      show it ∈ Record.faceReading (r.faces.getD (r.sbI₁ d) ([], [], 0))
      rw [e]; simp only [List.mem_append] at hit ⊢; tauto
    have hin₂I : ∀ it ∈ Record.faceReading (s₂.faces.getD (r.sbI₂ d) ([], [], 0)), it ∈ s₂.allItems :=
      fun it hit => (mem_allItems_faces s₂ it).mpr ⟨_, htr₂.fi_lt, hit⟩
    have hin₁I : ∀ it ∈ Record.faceReading (s₂.faces.getD (r.sbI₁ d) ([], [], 0)), it ∈ s₂.allItems :=
      fun it hit => (mem_allItems_faces s₂ it).mpr ⟨_, htr₁.fi_lt, hit⟩
    have hside : ∀ c, r.sbSide2b d c = [⟨2 * r.sbKeyBound, some c, p⟩] := fun c => by
      unfold Record.sbSide2b; rw [hsI]
    have hcross : r.sbSideCross d = [(0, RTree.crossing (2 * r.sbKeyBound) p false (.equality .nil))] := by
      unfold Record.sbSideCross; rw [hsI]
    have hpI := hPI p hsI
    obtain ⟨x₀, st⟩ := Record.LeftState.init (B₁ := (r.sbY₁ d ++ r.sbRotO₁ d).map (relabel r.sbKeyBound (r.sbRrKeys d)) ++ r.sbSide2b d true)
      (N₂ := r.sbSide2b d false ++ (r.sbRest₂ d ++ r.sbZ₂ d ++ r.sbRotO₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d)))
      (CrD := r.sbSideCross d) ops hI hfs hFS hRF hcovF (hWL _) (hOW _) F₄
      (by have e := hsh₄; rw [hsh] at e; exact e)
      (by rw [hvt₄, hcross, hv]; rfl) (by rw [hl₄, hl])
      hno₄
      (by rw [hr₁₄, hside])
      (by rw [hr₂₄, hRot₂, hJI, hside]; simp)
      (by rw [hc₁₄, hc₁]) hc₂₄
      (by rw [hc₁₄, exprLegs_congr hp₄ he₄]; exact htr₁.legs)
      (by
        rw [hp₄, htr₁.words, hRot₁, hside, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, hw2b, hYw]
        simp only [List.map_append, List.flatMap_append, List.append_assoc]
        congr 1
        · exact List.flatMap_congr fun it hit => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
            exact (hiwN _ (hold₂ x (hm₁ x (List.mem_append_left _ hx)))).symm
        · congr 1
          exact List.flatMap_congr fun it hit => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hit
            exact (hiwN _ (hold₂ x (hm₁ x (by rw [hRot₁]; simp [hx])))).symm)
      hin₁
      (fun it hit => by
        obtain ⟨f, hf, hit⟩ := (mem_allItems_faces s₄ it).mp hit
        by_cases h₂ : f = r.sbI₂ d
        · subst h₂
          rw [hr₂₄] at hit
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hit
          rcases hit with rfl | hit | hit
          · simp only; omega
          · have := hall₂ it (hin₂I it (by rw [htr₂.reading]; simp only [List.mem_append]; tauto)); omega
          · have := hall₂ it (hin₁I it (by rw [htr₁.reading, hRot₁]; simp [hit])); omega
        · by_cases h₁ : f = r.sbI₁ d
          · subst h₁
            rw [hr₁₄] at hit
            simp only [List.mem_append, List.mem_singleton] at hit
            rcases hit with hit | rfl
            · have := hall₂ it (hin₁I it (by
                rw [htr₁.reading, hRot₁]; simp only [List.map_append, List.mem_append] at hit ⊢; tauto)); omega
            · simp only; omega
          · rw [hoth₄ f h₁ h₂] at hit
            have := hall₂ it ((mem_allItems_faces s₂ it).mpr ⟨f, by rw [← hl₄]; exact hf, hit⟩); omega)
      (fun x hx => by
        rcases (hcr₄ x).mp hx with rfl | hx'
        · simp only; omega
        · have := tk₁ x hx'; omega)
      (fun x hx => by rw [hrd₄] at hx; exact tk₂ x hx)
      (fun {κ q q'} h₁ h₂ => by
        have back : ∀ {q : ℕ}, ((κ, q) ∈ Record.crossingItems s₄ ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s₄) →
            (κ = 2 * r.sbKeyBound ∧ q = p) ∨
              ((κ, q) ∈ Record.crossingItems s₂ ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s₂) := by
          intro q hq
          rcases hq with hq | ⟨e, hq⟩
          · rcases (hcr₄ _).mp hq with e' | hq'
            · simp only [Prod.mk.injEq] at e'; exact .inl e'
            · exact .inr (.inl hq')
          · rw [hrd₄] at hq; exact .inr (.inr ⟨e, hq⟩)
        rcases back h₁ with ⟨e₁, rfl⟩ | h₁' <;> rcases back h₂ with ⟨e₂, rfl⟩ | h₂'
        · rfl
        · exfalso; subst e₁
          rcases h₂' with h₂' | ⟨e, h₂'⟩
          · have := tk₁ _ h₂'; simp only at this; omega
          · have := tk₂ _ h₂'; simp only at this; omega
        · exfalso; subst e₂
          rcases h₁' with h₁' | ⟨e, h₁'⟩
          · have := tk₁ _ h₁'; simp only at this; omega
          · have := tk₂ _ h₁'; simp only at this; omega
        · exact tkey h₁' h₂')
      (fun x hx => by
        rcases (hcr₄ x).mp hx with rfl | hx'
        · exact hpI
        · have := tcN x hx'; omega)
      (fun x hx => by rw [hrd₄] at hx; exact trN x hx)
      (fun x hx => (hcr₄ x).mpr (.inr (by rw [tcr]; exact hx)))
      (by rw [hrd₄, trd])
      (fun κ hκ c => by
        have e : Record.sideDual s₄ = Record.sideDual s₃ := by funext κ' c'; unfold Record.sideDual; rw [hinv₄]
        rw [e, hs₃, cupWrap_sideDual_ne s₂ _ _ _ _ _ _ _ (by omega) c, tsd])
      (fun it hit => by rw [hiwN it (by omega), tiw])
      (fun f h₁ h₂ => by rw [hoth₄ f h₁ h₂, ho f h₁ h₂])
      (by rw [hd₄, hd _ hFS.i₁_lt]) (by rw [hd₄, hd _ hFS.i₂_lt])
    exact ⟨rs ++ [s₃, s₄], ta₁, x₀, hchain, fun hrw => by
      rw [hlast']; exact hoc₂.trans (hoc₄ (plusRunInvW_of_links hrw hch)), by rw [hlast']; exact st⟩

set_option maxHeartbeats 1000000 in
/-- **From the record after the cups of the trees of the left side to the record before the juxtaposition.** -/
theorem Record.LeftState.finish_occs (hI : RunInv K r) (h : SBShape r d) (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) (hfs : r.FormsSound K Kt)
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
      Record.OldOccs Cat K r.program.length s (r.sbPreMerge d ops) ∧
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
  have hNs : r.program.length ≤ s.program.length := by rw [hp]; exact sbF_len_ge (Cat := Cat) ops hI hfs hFS
  have hRot : ∃ sR : Record, ∃ rsR : List Record, List.IsChain (Record.RunLink Cat K) (s :: rsR) ∧
      Record.OldOccs Cat K r.program.length s sR ∧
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
      refine ⟨s, [], .singleton s, Record.OldOccs.refl _ _, rfl, rfl, rfl, ?_, ?_, fun f _ => rfl, st.wf⟩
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
      obtain ⟨hL, FR, _Yr, _Cr, RC⟩ := Record.rotWrap_link st.wf (hp ▸ hWL) (hp ▸ hOW) hfa st.rd₁
        (c'' := (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).exprs.length + 4) (n := ((Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).program.word P₃).length)
        (by rw [st.con₁]; show s.exprs[_]? = _; rw [he]; exact hexF)
        (by rw [st.con₁]; have : (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).contentOf 0 < (Record.sbCupsP 0 (r.sbPr₂ d ops).program (r.sbLeftPieces d) 0 (r.sbPr₂ d ops)).exprs.length := Record.found_lt S₃.nodes hFpr; omega) hn
      refine ⟨_, [_], .cons_cons hL (.singleton _), RC.oldOccs hNs, rfl, rfl, ?_, ?_, ?_, fun f hf => ?_, FR⟩
      · show (s.faces.set _ _).length = _; rw [List.length_set]
      · show Record.faceReading ((s.faces.set (r.sbI₁ d) _).getD (r.sbI₁ d) ([], [], 0)) = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfa, Option.getD_some, faceReading_single]
      · show ((s.faces.set (r.sbI₁ d) _).getD (r.sbI₁ d) ([], [], 0)).2.2 = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hfa, Option.getD_some, hc₄₀, hcon]
      · show (s.faces.set (r.sbI₁ d) _).getD f ([], [], 0) = _
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hf)]
  obtain ⟨sR, rsR, hchR, hocR, hlastR, hshR, hlenR, hrR, hcR, hothR, FsR⟩ := hRot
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
  refine ⟨_, hchain, by rw [hlast]; rfl, hocR.trans (SD.oldOccs.trans hFl.oldOccs), FpM, fun κ p p' h₁ h₂ => ?_⟩
  have e : ∀ x, x ∈ Record.crossingItems (r.sbPreMerge d ops) ↔ x ∈ Record.crossingItems s := by
    intro x
    rw [hFl.crossings x]
    have htr : (r.sbPreFlip d ops).trees = s.trees := by
      unfold Record.trees; rw [hvtF, hvR, show (r.sbPreFlip d ops).stretches = s.stretches from
        (st.stretches ops).symm ▸ rfl]
    unfold Record.crossingItems; rw [htr]
  exact st.key (.inl ((e _).mp h₁)) (.inl ((e _).mp h₂))

end Left

end SymPlGH.Paper.Section14Record
