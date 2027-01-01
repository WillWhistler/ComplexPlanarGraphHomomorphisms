module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergePipe

/-!
# The merged content of the shaded bigon as a row on the record before the juxtaposition (Lemma 14.23)

On the record before the juxtaposition (`Record.sbPreMerge`), whose two faces across the bigon hold the contents of
the pipeline after the cups and read `Record.sbRead₂` and `Record.sbRead₁`, the merged content of the shaded bigon
is their juxtaposition followed by a row of steps on the target items and the reading (`MgItemsRun`,
`Record.sbMerge_row`): the rotations past the far side of the crossing `2b` and the rest of the entry of `P_x`
(`Record.sbRotIts`), which go from the head of the reading to its back, and the closings at the removed crossings,
which take their sides out (`SbMergeCloses`). The reading of the pipeline the closings are placed on
(`Record.sbReading₀`) has the same keys and nodes as the rotated reading (`ItemsMatch`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A content with target items in a covered well-typed record has an expansion.** -/
theorem Record.plusAt_some {r : Record} (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hwt : r.WellTyped K) (hcov : r.Covered Cat K) {c : ℕ} {src tgt : List Item}
    (h : r.exprLegs K c = some (src, tgt)) : ∃ x, Record.plusAt Cat (Cat.legTag r.program) K r c = some x := by
  have hleg : ∀ i j o a, a ∈ Cat.letters → CExpr.Typed P.X (Cat.plusProgram r.program)
      (Cat.idLeg r.program i j o a) [P.X.letterOf a] [P.X.letterOf a] := fun i j o a ha =>
    typed_congr (typed_identity _) (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
      (by simp [portW, portWordAt, Cat.word_leafAddr r.program a ha])
  obtain ⟨y, hy, -⟩ := PlusCatalogue.typed_fold r K (Cat.idLeg r.program) hleg hl hold hwt r.exprs [] [] 0
    rfl rfl rfl hcov (fun j la h => by simp at h) c (src, tgt) h
  have hrel := forall₂_getD (plusFrom_legRel Cat r.program (leg₁ := Cat.legTag r.program)
    (leg₂ := Cat.idLeg r.program) K (r.exprLegs K) r.exprs 0 List.Forall₂.nil) c
  rw [hy] at hrel
  unfold Record.plusAt
  generalize (Cat.plusFrom r.program (Cat.legTag r.program) K (r.exprLegs K) 0 [] r.exprs).getD c none = X at hrel ⊢
  cases hrel with
  | some hxy => exact ⟨_, rfl⟩

theorem forall₂_append_sb {α β : Type} {Rel : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β}, List.Forall₂ Rel l₁ m₁ → List.Forall₂ Rel l₂ m₂ →
      List.Forall₂ Rel (l₁ ++ l₂) (m₁ ++ m₂)
  | [], _, [], _, .nil, h => h
  | _ :: _, _, _ :: _, _, .cons hab h, h' => .cons hab (forall₂_append_sb h h')

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (r : Record) (d : ℕ) (ops : KitFormOps K Kt letters bank Gen)

/-- The items of the reading past which the merged content is rotated: the far side of `2b` and the rest of the
entry of `P_x`, read through the re-rooting. -/
def sbRotIts : List RItem := (r.sbSide2b d true ++ r.sbRest₂ d).map (relabel r.sbKeyBound (r.sbRrKeys d))

/-- The rest of the reading of the second face. -/
def sbRead₂' : List RItem :=
  (r.sbZ₂ d ++ r.sbRotO₂ d ++ sbStretchNear (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1).map
    (relabel r.sbKeyBound (r.sbRrKeys d))

/-- **The merged reading after the last rotation.** -/
def sbMergedRot : List RItem := r.sbRead₂' d ++ r.sbRead₁ d ++ r.sbRotIts d

/-- The items of the pipeline for the last rotation. -/
def sbRotItems : List Item :=
  (match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++ (r.sbRest₂ d).map r.itemOf

theorem sbRead₂_split : r.sbRead₂ d = r.sbRotIts d ++ r.sbRead₂' d := by
  simp [sbRead₂, sbRotIts, sbRead₂', List.append_assoc]

theorem relabel_node (B : ℕ) (keys : List ℕ) (it : RItem) : (relabel B keys it).node = it.node := by
  unfold relabel; split <;> rfl

theorem sbRotItems_match :
    List.Forall₂ (fun it a => ∃ b, it = Item.node a.node b) (r.sbRotItems d) (r.sbRotIts d) := by
  unfold sbRotItems sbRotIts
  rw [List.map_append]
  refine forall₂_append_sb ?_ ?_
  · unfold sbSide2b
    cases (r.sbParts d).sI.1 with
    | none => exact .nil
    | some p => exact .cons ⟨true, by simp [relabel_node]⟩ .nil
  · induction (r.sbRest₂ d) with
    | nil => exact .nil
    | cons x l ih =>
      obtain ⟨b, hb⟩ := itemOf_node r x
      exact .cons ⟨b, by rw [hb, relabel_node]⟩ ih

/-- **The pipeline after the cups**: its forms, its found contents and its faces. -/
theorem sbPr₄_stage (Cat : PlusCatalogue P) (hI : RunInv K r) (hfs : r.FormsSound K Kt) (hFS : SBFaceShape r d) :
    (∀ h ∈ (r.sbPr₄ d ops).forms, h.node < (r.sbPr₄ d ops).exprs.length) ∧ (r.sbPr₄ d ops).Found 0 ∧
      (r.sbPr₄ d ops).Found 1 ∧ 1 < (r.sbPr₄ d ops).faces.length ∧
      (r.sbPr₄ d ops).contentOf 0 ≠ (r.sbPr₄ d ops).contentOf 1 := by
  have hm₁ := sbF₁_mem hFS
  have hm₂ := sbF₂_mem hFS
  set r₀ := r.sbScratch d with hr₀
  have hn₀ : ∀ h ∈ r₀.forms, h.node < r₀.exprs.length := fun h hh => (hfs.1 h hh).1
  have hfl₀ : 2 ≤ r₀.faces.length := by show 2 ≤ (r.sbF₁ d :: r.sbF₂ d :: r.sbRestFaces d).length; simp
  have hc₀ : r₀.contentOf 0 = (r.sbF₁ d).2.2 := rfl
  have hc₁ : r₀.contentOf 1 = (r.sbF₂ d).2.2 := rfl
  have hF₀ : r₀.Found 0 := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₁
    exact (r₀.found_iff 0).mpr ⟨g, hg, hgn.trans hc₀.symm⟩
  have hF₁ : r₀.Found 1 := by
    obtain ⟨g, hg, hgn⟩ := hfs.2 _ hm₂
    exact (r₀.found_iff 1).mpr ⟨g, hg, hgn.trans hc₁.symm⟩
  have hne₀ : r₀.contentOf 1 ≠ r₀.contentOf 0 := by
    rw [hc₀, hc₁]
    intro h
    apply hFS.ne
    have hnd := hI.contentsFree.1
    have e₁ : r.sbF₁ d = r.faces[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d)]'hFS.i₁_lt := by
      show r.faces.getD _ _ = _; rw [List.getD_eq_getElem _ _ hFS.i₁_lt]
    have e₂ : r.sbF₂ d = r.faces[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d)]'hFS.i₂_lt := by
      show r.faces.getD _ _ = _; rw [List.getD_eq_getElem _ _ hFS.i₂_lt]
    rw [e₁, e₂] at h
    have h' : (r.faces.map fun f => f.2.2)[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbP d)]'(by simpa using hFS.i₂_lt) =
        (r.faces.map fun f => f.2.2)[SymPlGH.Paper.Section14Record.faceOf r (r.graph.sbQ d)]'(by simpa using hFS.i₁_lt) := by simpa using h
    exact ((List.Nodup.getElem_inj_iff hnd).mp h').symm
  set r₁ := Record.rotItems ops 0 ((r.sbRot₁ d).map r.itemOf) r₀ with hr₁
  have A₁ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀
  have K₁ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 0 ((r.sbRot₁ d).map r.itemOf) hn₀ (by omega)
  have hF₁₀ : r₁.Found 0 := K₁.found hF₀
  have hF₁₁ : r₁.Found 1 := K₁.foundOther 1 (by decide) hne₀ hF₁
  have hne₁ : r₁.contentOf 1 ≠ r₁.contentOf 0 := Record.FaceKeep.distinct hn₀ A₁ K₁ (by decide) hne₀ hF₁
  set r₂ := Record.rotItems ops 1 ((r.sbRot₂ d).map r.itemOf) r₁ with hr₂
  have A₂ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
  have K₂ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 1 ((r.sbRot₂ d).map r.itemOf) A₁.nodes
    (by rw [A₁.faces]; omega)
  have hF₂₁ : r₂.Found 1 := K₂.found hF₁₁
  have hF₂₀ : r₂.Found 0 := K₂.foundOther 0 (by decide) hne₁.symm hF₁₀
  have hne₂ : r₂.contentOf 0 ≠ r₂.contentOf 1 := Record.FaceKeep.distinct A₁.nodes A₂ K₂ (by decide) hne₁.symm hF₁₀
  set r₃ := Record.sbWrapF ops 0 (r.sbLeftPieces d)
    (r.sbParts d).sLL.1 r₂ with hr₃
  have A₃ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes 0
    (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have K₃ := Record.FaceKeep.sbWrapF (Cat := Cat) (K := K) ops A₂.nodes (fi := 0) (by rw [A₂.faces, A₁.faces]; omega)
    (r.sbLeftPieces d) (r.sbParts d).sLL.1
  have hF₃₀ : r₃.Found 0 := K₃.found hF₂₀
  have hF₃₁ : r₃.Found 1 := K₃.foundOther 1 (by decide) hne₂.symm hF₂₁
  have hne₃ : r₃.contentOf 1 ≠ r₃.contentOf 0 := Record.FaceKeep.distinct A₂.nodes A₃ K₃ (by decide) hne₂.symm hF₂₁
  have A₄ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes 1 (r.sbIPieces d)
    (r.sbParts d).sI.1
  have K₄ := Record.FaceKeep.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes (fi := 1)
    (by rw [A₃.faces, A₂.faces, A₁.faces]; omega) (r.sbIPieces d) (r.sbParts d).sI.1
  exact ⟨A₄.nodes, K₄.foundOther 0 (by decide) hne₃.symm hF₃₀, K₄.found hF₃₁,
    by show 1 < (r.sbPr₄ d ops).faces.length; rw [show r.sbPr₄ d ops = Record.sbWrapF ops 1 (r.sbIPieces d)
      (r.sbParts d).sI.1 r₃ from rfl, A₄.faces, A₃.faces, A₂.faces, A₁.faces]; omega,
    Record.FaceKeep.distinct A₃.nodes A₄ K₄ (by decide) hne₃.symm hF₃₀⟩

/-- The pipeline after the cups extends the program of the move. -/
theorem sbPr₄_grows : ∃ more, (r.sbPr₄ d ops).program = (r.sb d).program ++ more := by
  have step : ∀ (a b c : WordProgram), (∃ m, b = a ++ m) → (∃ m, c = b ++ m) → ∃ m, c = a ++ m := by
    rintro a b c ⟨m, rfl⟩ ⟨m', rfl⟩; exact ⟨m ++ m', by simp⟩
  refine step _ (r.sbPr₃ d ops).program _ ?_ (Record.sbWrapF_grows ops 1 _ _ _)
  refine step _ (r.sbPr₂ d ops).program _ ?_ (Record.sbWrapF_grows ops 0 _ _ _)
  refine step _ (r.sbPr₁ d ops).program _ ?_ (Record.rotItems_grows ops 1 _ _)
  refine step _ (r.sbScratch d).program _ ⟨[], by simp [Record.sbScratch]⟩ (Record.rotItems_grows ops 0 _ _)

theorem sbPreMerge_content (h₁ : r.sbI₁ d < r.faces.length) (h₂ : r.sbI₂ d < r.faces.length)
    (hne : r.sbI₁ d ≠ r.sbI₂ d) (hlen : (r.sbRrE d ops).faces.length = r.faces.length) :
    Record.faceContent (r.sbPreMerge d ops) (r.sbI₂ d) = (r.sbPr₄ d ops).contentOf 1 ∧
      Record.faceContent (r.sbPreMerge d ops) (r.sbI₁ d) = (r.sbPr₄ d ops).contentOf 0 ∧
      Record.faceReading ((r.sbPreMerge d ops).faces.getD (r.sbI₂ d) ([], [], 0)) = r.sbRead₂ d ∧
      Record.faceReading ((r.sbPreMerge d ops).faces.getD (r.sbI₁ d) ([], [], 0)) = r.sbRead₁ d := by
  have l1 : r.sbI₁ d < ((r.sbRrE d ops).faces).length := by rw [hlen]; exact h₁
  have l2 : r.sbI₂ d < ((r.sbRrE d ops).faces.set (r.sbI₁ d) ((r.faces.getD (r.sbI₁ d) ([], [], 0)).1,
      [r.sbRead₁ d], (r.sbPr₄ d ops).contentOf 0)).length := by rw [List.length_set, hlen]; exact h₂
  have g2 : (r.sbPreMerge d ops).faces.getD (r.sbI₂ d) ([], [], 0) =
      ((r.faces.getD (r.sbI₂ d) ([], [], 0)).1, [r.sbRead₂ d], (r.sbPr₄ d ops).contentOf 1) := by
    show ((_ : List _).set (r.sbI₂ d) _).getD _ _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self l2]; rfl
  have g1 : (r.sbPreMerge d ops).faces.getD (r.sbI₁ d) ([], [], 0) =
      ((r.faces.getD (r.sbI₁ d) ([], [], 0)).1, [r.sbRead₁ d], (r.sbPr₄ d ops).contentOf 0) := by
    show ((_ : List _).set (r.sbI₂ d) _).getD _ _ = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne), List.getElem?_set_self l1]; rfl
  refine ⟨by unfold Record.faceContent; rw [g2], by unfold Record.faceContent; rw [g1], ?_, ?_⟩
  · rw [g2]; simp [Record.faceReading]
  · rw [g1]; simp [Record.faceReading]

end Record

end SymPlGH.Paper.Section14Record
