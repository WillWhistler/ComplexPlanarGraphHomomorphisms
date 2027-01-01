module

public import SymPlGH.Paper.Section14RecordPlusRunsRotItemsChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCapStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergedCover

/-!
# The bare merged face of the shaded bigon (proof of Lemma 14.23)

A content whose last node is a rotation or a closing (`Record.LastStep`) does not expand to a juxtaposition
(`Record.LastStep.not_tensor`). A rotation past a nonempty list of items and the closings of a nonempty list of
removed crossings end with such a node (`Record.lastStep_rotItems`, `Record.lastStep_sbCloses`). So when the merged
content of the shaded bigon expands to the juxtaposition of the two stepped old contents, there are no removed
crossings and no rotation to the reading (`Record.sbBare_shape`): the string of `I` has no node and the entry of
`P_x` holds only the items of `J`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **A content whose last node is a rotation or a closing.** -/
def Record.LastStep (R : Record) (c : ℕ) : Prop :=
  (∃ a n, R.exprs[c]? = some (.rotate a n) ∧ a < c) ∨ (∃ a n p, R.exprs[c]? = some (.close a n p) ∧ a < c)

/-- **A rotation or a closing expands to no juxtaposition.** -/
theorem Record.LastStep.not_tensor {R : Record} {c : ℕ} (h : R.LastStep c) {x : CExpr P.R.signature}
    {t : List Item} (hx : Record.ExpAt Cat K R c x t) : ∀ y z, x ≠ .tensor y z := by
  intro y z e
  subst e
  have hp := hx.1
  unfold Record.plusAt at hp
  rcases h with ⟨a, n, he, ha⟩ | ⟨a, n, p, he, ha⟩
  · obtain ⟨hc, hec⟩ := List.getElem?_eq_some_iff.mp he
    rw [PlusCatalogue.plusFrom_rotate Cat R.program _ K _ _ hc hec ha] at hp
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨_, _, _, _, _, _, e⟩ := hp
    simp [PlusCatalogue.rotE] at e
  · obtain ⟨hc, hec⟩ := List.getElem?_eq_some_iff.mp he
    rw [PlusCatalogue.plusFrom_close (Cat := Cat) (ws := R.program) _ K _ _ hc hec ha] at hp
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hp
    obtain ⟨_, _, _, _, _, _, _, _, e⟩ := hp
    cases e

section Steps

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **A rotation past one item ends with a rotation.** -/
theorem Record.lastStep_rotItemFace {s R : Record} {fi : ℕ} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length)
    (hF : s.Found fi) (hfi : fi < s.faces.length) (it : Item) (hR : (s.rotItemFace ops fi it).Extends R) :
    R.LastStep ((s.rotItemFace ops fi it).contentOf fi) := by
  have hlt := Record.found_lt hn hF
  left
  rcases it with ⟨p, b⟩ | a
  · obtain ⟨hc, he⟩ := Record.rotItemFace_node ops hF hfi p b
    rw [hc]
    exact ⟨_, _, hR.getElem?_mg he, by omega⟩
  · obtain ⟨hc, he⟩ := Record.rotFace_node ops (pr := s.pushWord (.letter a.1 (!a.2))) hF hfi s.program.length 1
    have e : s.rotItemFace ops fi (.wire a) = (s.pushWord (.letter a.1 (!a.2))).rotFace ops fi s.program.length 1 := rfl
    rw [e] at hR ⊢
    rw [hc]
    exact ⟨_, _, hR.getElem?_mg he, by show s.contentOf fi < s.exprs.length + 4; omega⟩

/-- **A rotation past a nonempty list of items ends with a rotation.** -/
theorem Record.lastStep_rotItems (Cat : PlusCatalogue P) {R : Record} {fi : ℕ} :
    ∀ (its : List Item) {s : Record}, its ≠ [] → (∀ h ∈ s.forms, h.node < s.exprs.length) → s.Found fi →
      fi < s.faces.length → (Record.rotItems ops fi its s).Extends R →
      R.LastStep ((Record.rotItems ops fi its s).contentOf fi)
  | [], _, h, _, _, _, _ => absurd rfl h
  | [it], s, _, hn, hF, hfi, hR => Record.lastStep_rotItemFace ops hn hF hfi it hR
  | it :: it' :: its, s, _, hn, hF, hfi, hR => by
    have S := Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hn fi it
    have KK := Record.FaceKeep.rotItemFace (Cat := Cat) (K := K) ops hn hfi it
    exact Record.lastStep_rotItems Cat (it' :: its) (s := s.rotItemFace ops fi it) (List.cons_ne_nil _ _) S.nodes
      (KK.found hF) (by rw [S.faces]; exact hfi) hR

/-- **A closing keeps the form of the content found.** -/
theorem Record.found_sbClose {s : Record} {fi : ℕ} (hF : s.Found fi) (hfi : fi < s.faces.length) (pos p : ℕ)
    (dual : Bool) : (s.sbClose fi pos p dual).Found fi := by
  set r₀ : Record := if dual then { s with program := s.program ++ [.dual p] } else s with hr₀
  set p₀ := if dual then s.program.length else p with hp₀
  have hF₀ : r₀.Found fi := by cases dual <;> exact hF
  have hfi₀ : fi < r₀.faces.length := by cases dual <;> exact hfi
  have e : s.sbClose fi pos p dual = match r₀.formOfNode (r₀.contentOf fi) with
      | some fm =>
        ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
          fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
      | none => r₀ := rfl
  rw [e]
  unfold Record.Found at hF₀
  cases hfm : r₀.formOfNode (r₀.contentOf fi) with
  | none => rw [hfm] at hF₀; cases hF₀
  | some fm =>
    simp only
    unfold Record.Found
    have hc : ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
        (r₀.exprs.length + 1)).contentOf fi = r₀.exprs.length + 1 := by
      rw [Record.setContent_contentOf, if_pos ⟨rfl, by rw [pushExprs_faces]; exact hfi₀⟩]
    show ((Record.setForm _ fm.node _).formOfNode
      ((Record.setForm _ fm.node _).contentOf fi)).isSome = true
    have hc' : (Record.setForm ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
        (r₀.exprs.length + 1)) fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩).contentOf fi =
        r₀.exprs.length + 1 := hc
    rw [hc']
    refine found_setForm_new rfl ⟨fm, ?_, rfl⟩
    show fm ∈ (r₀.pushExprs _).forms
    rw [pushExprs_forms]
    exact List.mem_of_find?_eq_some hfm

/-- **A closing ends with a closing.** -/
theorem Record.lastStep_sbClose {s R : Record} {fi : ℕ} (hn : ∀ h ∈ s.forms, h.node < s.exprs.length)
    (hF : s.Found fi) (hfi : fi < s.faces.length) (pos p : ℕ) (dual : Bool) (hR : (s.sbClose fi pos p dual).Extends R) :
    R.LastStep ((s.sbClose fi pos p dual).contentOf fi) := by
  set r₀ : Record := if dual then { s with program := s.program ++ [.dual p] } else s with hr₀
  set p₀ := if dual then s.program.length else p with hp₀
  have hF₀ : r₀.Found fi := by cases dual <;> exact hF
  have hfi₀ : fi < r₀.faces.length := by cases dual <;> exact hfi
  have hn₀ : ∀ h ∈ r₀.forms, h.node < r₀.exprs.length := by cases dual <;> exact hn
  have e : s.sbClose fi pos p dual = match r₀.formOfNode (r₀.contentOf fi) with
      | some fm =>
        ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi (r₀.exprs.length + 1)).setForm
          fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
      | none => r₀ := rfl
  rw [e] at hR ⊢
  unfold Record.Found at hF₀
  cases hfm : r₀.formOfNode (r₀.contentOf fi) with
  | none => rw [hfm] at hF₀; cases hF₀
  | some fm =>
    rw [hfm] at hR
    simp only at hR ⊢
    have hnode := Record.find?_node_eq hfm
    have hfmn : fm.node < r₀.exprs.length := hn₀ fm (List.mem_of_find?_eq_some hfm)
    have hc : ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
        (r₀.exprs.length + 1)).contentOf fi = r₀.exprs.length + 1 := by
      rw [Record.setContent_contentOf, if_pos ⟨rfl, by rw [pushExprs_faces]; exact hfi₀⟩]
    have he : (r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).exprs[r₀.exprs.length + 1]? =
        some (.close fm.node pos p₀) := pushExprs_getElem? r₀ _ 1 _ rfl
    right
    refine ⟨fm.node, pos, p₀, ?_, ?_⟩
    · show R.exprs[(Record.setForm _ fm.node _).contentOf fi]? = _
      have hc' : (Record.setForm ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
          (r₀.exprs.length + 1)) fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩).contentOf fi =
          r₀.exprs.length + 1 := hc
      rw [hc']
      exact hR.getElem?_mg he
    · show fm.node < (Record.setForm _ fm.node _).contentOf fi
      have hc' : (Record.setForm ((r₀.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]).setContent fi
          (r₀.exprs.length + 1)) fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩).contentOf fi =
          r₀.exprs.length + 1 := hc
      rw [hc']; omega

/-- **The closings of a nonempty list of removed crossings end with a closing.** -/
theorem Record.lastStep_sbCloses (Cat : PlusCatalogue P) (K : RecordKit) (ws : WordProgram) {R : Record} {fi : ℕ} :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) {s : Record}, l ≠ [] →
      (∀ h ∈ s.forms, h.node < s.exprs.length) → (∀ x ∈ l, x.2.1 < s.program.length) → s.Found fi →
      fi < s.faces.length → (Record.sbCloses ws fi l its s).Extends R →
      R.LastStep ((Record.sbCloses ws fi l its s).contentOf fi)
  | [], _, _, h, _, _, _, _, _ => absurd rfl h
  | [(key, p, inv)], its, s, _, hn, _, hF, hfi, hR =>
    Record.lastStep_sbClose hn hF hfi _ p (!inv) hR
  | (key, p, inv) :: x :: rest, its, s, _, hn, hl, hF, hfi, hR => by
    have h₁ := Record.FaceStepE.sbClose (Cat := Cat) (K := K) hn fi
      (sbItemsLen ws (its.takeWhile fun it => decide (it.key ≠ key))) p (hl _ List.mem_cons_self) (!inv)
    exact Record.lastStep_sbCloses Cat K ws (x :: rest) _ (List.cons_ne_nil _ _) h₁.nodes
      (fun y hy => lt_of_lt_of_le (hl y (List.mem_cons_of_mem _ hy)) h₁.ext.programLength_le)
      (Record.found_sbClose hF hfi _ p (!inv)) (by rw [h₁.faces]; exact hfi) hR


/-- **The juxtaposition keeps the form of the merged content found.** -/
theorem Record.found_sbJuxt {s : Record} (h1 : 1 < s.faces.length) (hf₁ : s.Found 1) (hf₀ : s.Found 0)
    (hne : s.contentOf 1 ≠ s.contentOf 0) : (s.sbJuxt ops 1 0).Found 1 := by
  obtain ⟨f₁, e₁⟩ := Option.isSome_iff_exists.mp hf₁
  obtain ⟨f₂, e₂⟩ := Option.isSome_iff_exists.mp hf₀
  have n₁ := Record.find?_node_eq e₁
  have n₂ := Record.find?_node_eq e₂
  unfold Record.Found Record.sbJuxt
  rw [e₁, e₂]
  simp only
  rw [Record.formOfNode, List.find?_isSome]
  refine ⟨⟨s.exprs.length + 4, ops.gatherR f₁.right f₁.left f₂.right f₂.left,
    ops.gatherL f₁.right f₁.left f₂.right f₂.left, s.exprs.length + 3⟩, ?_, ?_⟩
  · refine List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
    · rw [pushExprs_forms]; exact List.mem_of_find?_eq_some e₁
    · simp only [decide_eq_true_eq]; rw [n₁, n₂]; exact hne
  · simp only [decide_eq_true_eq]
    unfold Record.contentOf
    simp only [List.getD_eq_getElem?_getD, List.getElem?_modify, pushExprs_faces]
    rw [List.getElem?_eq_getElem h1]; simp

end Steps


/-! ## The bare merged face -/

section Bare

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **When the merged content expands to a juxtaposition, there are no removed crossings and no rotation to the
reading.** -/
theorem Record.sbBare_shape {r : Record} {d : ℕ} (hI : RunInv K r) (hfs : r.FormsSound K Kt)
    (hFS : SBFaceShape r d) {y z : CExpr P.R.signature} {t : List Item}
    (hz : Record.ExpAt Cat K (r.sbF d ops) ((r.sbPipe d ops).contentOf 0) (.tensor y z) t) :
    NormStep.stubs (r.sbParts d).steps = [] ∧
      (match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++
        (r.sbRest₂ d).map r.itemOf = [] := by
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
  set r₄ := Record.sbWrapF ops 1 (r.sbIPieces d) (r.sbParts d).sI.1 r₃ with hr₄
  have A₄ := Record.FaceStepE.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes 1 (r.sbIPieces d)
    (r.sbParts d).sI.1
  have K₄ := Record.FaceKeep.sbWrapF (Cat := Cat) (K := K) ops A₃.nodes (fi := 1)
    (by rw [A₃.faces, A₂.faces, A₁.faces]; omega) (r.sbIPieces d) (r.sbParts d).sI.1
  have hF₄₁ : r₄.Found 1 := K₄.found hF₃₁
  have hF₄₀ : r₄.Found 0 := K₄.foundOther 0 (by decide) hne₃.symm hF₃₀
  have hne₄ : r₄.contentOf 1 ≠ r₄.contentOf 0 :=
    (Record.FaceKeep.distinct A₃.nodes A₄ K₄ (by decide) hne₃.symm hF₃₀).symm
  have hfl₄ : 1 < r₄.faces.length := by rw [A₄.faces, A₃.faces, A₂.faces, A₁.faces]; omega
  obtain ⟨J₁, J₂, J₃, -⟩ := Record.sbJuxt_exp (Cat := Cat) (K := K) ops A₄.nodes hfl₄ hF₄₁ hF₄₀
  set r₅ := (r₄.sbJuxt ops 1 0).dropFace 0 with hr₅
  have hn₅ : ∀ h ∈ r₅.forms, h.node < r₅.exprs.length := J₃
  have hF₅ : r₅.Found 0 := by
    have := Record.found_sbJuxt ops hfl₄ hF₄₁ hF₄₀ hne₄
    unfold Record.Found at this ⊢
    rw [hr₅, Record.dropFace_contentOf_zero]; exact this
  have hfl₅ : 0 < r₅.faces.length := by
    show 0 < ((r₄.sbJuxt ops 1 0).faces.eraseIdx 0).length
    have hj : 1 < (r₄.sbJuxt ops 1 0).faces.length := by rw [J₂]; exact hfl₄
    rw [List.length_eraseIdx]
    simp only [show 0 < (r₄.sbJuxt ops 1 0).faces.length by omega, if_true]
    omega
  set its₆ := (match (r.sbParts d).sI.1 with | some p => [Item.node p true] | none => []) ++
    (r.sbRest₂ d).map r.itemOf with hits₆
  set r₆ := Record.rotItems ops 0 its₆ r₅ with hr₆
  have A₆ := Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 its₆ hn₅
  have K₆ := Record.FaceKeep.rotItems (Cat := Cat) (K := K) ops 0 its₆ hn₅ hfl₅
  have E₀₆ : r₀.Extends r₆ :=
    A₁.ext.trans_mg (A₂.ext.trans_mg (A₃.ext.trans_mg (A₄.ext.trans_mg (J₁.trans_mg
      ((extends_of_program (s := r₄.sbJuxt ops 1 0) (s' := r₅) ⟨[], (List.append_nil _).symm⟩ rfl).trans_mg A₆.ext)))))
  have hpipe : r.sbPipe d ops = Record.sbCloses (r.sb d).program 0 (NormStep.stubs (r.sbParts d).steps)
      (r.sbReading₀ d) r₆ := rfl
  have hR : (r.sbPipe d ops).Extends (r.sbF d ops) := ⟨⟨[], (List.append_nil _).symm⟩, ⟨[], (List.append_nil _).symm⟩⟩
  have hstubs : NormStep.stubs (r.sbParts d).steps = [] := by
    by_contra hne
    have hl := Record.lastStep_sbCloses Cat K (r.sb d).program (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
      (s := r₆) hne A₆.nodes (fun x hx => lt_of_lt_of_le (Record.sb_stub_lt hI d x hx) E₀₆.programLength_le)
      (K₆.found hF₅) (by rw [A₆.faces]; exact hfl₅) (by rw [← hpipe]; exact hR)
    rw [← hpipe] at hl
    exact hl.not_tensor hz y z rfl
  refine ⟨hstubs, ?_⟩
  by_contra hne
  have hpipe' : r.sbPipe d ops = r₆ := by rw [hpipe, hstubs]; rfl
  have hR₆ : r₆.Extends (r.sbF d ops) := by have := hR; rwa [hpipe'] at this
  have hl := Record.lastStep_rotItems ops Cat its₆ (s := r₅) hne hn₅ hF₅ hfl₅ hR₆
  have hz' := hz
  rw [hpipe'] at hz'
  exact hl.not_tensor hz' y z rfl

end Bare

end SymPlGH.Paper.Section14Record
