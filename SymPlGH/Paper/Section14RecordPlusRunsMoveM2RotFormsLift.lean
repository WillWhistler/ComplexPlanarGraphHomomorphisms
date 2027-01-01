module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotFormsShape
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeOld
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceCodes

/-!
# The stored forms of a rotated content, old and new (Lemma 14.8, Lemma 14.23)

Against a record `s`, a record `V` with the five nodes of the rotation of the content of the face `fi` and the form
of that content replaced by the rotated form (`Record.RotFormShape`):

* the runs of every other stored form of `s` pass to `V` (`Record.RotFormShape.formRuns_old`): they pass to the
  extended record (`formRunsX_lift_lt`), the codes of the markers of their maps are kept (`codes_lift`), and the
  markers of the rotated content are those of the old content (`markers_rotE`);
* the runs of the rotated form follow from runs of its map and of its node on their expansions whose map carries the
  codes of the old map (`Record.RotFormShape.formRuns_new`), the codes of a map being distinct exactly when the list
  of its codes has no repetition (`codes_inj_iff_nodup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

/-! ## Codes of markers -/

section Codes

variable {n : ℕ} {S : CouponSignature n}

theorem filterMap_fst_sublist {β : Type} (F : ℕ × CExpr S → Option (ℕ × β))
    (hF : ∀ e y, F e = some y → y.1 = e.1) :
    ∀ l : List (ℕ × CExpr S), ((l.filterMap F).map Prod.fst).Sublist (l.map Prod.fst)
  | [] => by simp
  | e :: l => by
    rw [List.filterMap_cons]
    cases h : F e with
    | none => exact (filterMap_fst_sublist F hF l).cons _
    | some y =>
      rw [List.map_cons, List.map_cons, hF e y h]
      exact (filterMap_fst_sublist F hF l).cons₂ _

/-- The markers of an expression stand at distinct leaves. -/
theorem markers_fst_nodup (c : CExpr S) : ((markers c).map Prod.fst).Nodup := by
  unfold markers
  refine List.Nodup.sublist (filterMap_fst_sublist _ (fun e y h => ?_) _) (leavesFrom_nodup c 0)
  obtain ⟨o, d⟩ := e
  revert h
  cases d <;> simp
  rintro - - - rfl
  rfl

/-- **The markers of an expression with the same code are the same** exactly when its codes are distinct. -/
theorem codes_inj_iff_nodup (c : CExpr S) :
    (∀ e ∈ markers c, ∀ e' ∈ markers c, e.2.1 = e'.2.1 → e = e') ↔ (codesAt c 0).Nodup := by
  rw [← markers_codes]
  constructor
  · intro h
    exact List.Nodup.map_on (fun a ha b hb hab => h a ha b hb hab) (List.Nodup.of_map _ (markers_fst_nodup c))
  · intro h e he e' he' hc
    exact List.inj_on_of_nodup_map h he he' hc

theorem mem_codesAt_of_marker {c : CExpr S} {e : ℕ × ℕ × (ℕ × Bool)} (he : e ∈ markers c) :
    e.2.1 ∈ codesAt c 0 := by
  rw [← markers_codes]; exact List.mem_map.mpr ⟨e, he, rfl⟩

theorem marker_of_mem_codesAt {c : CExpr S} {l : ℕ} (hl : l ∈ codesAt c 0) :
    ∃ e ∈ markers c, e.2.1 = l := by
  rw [← markers_codes] at hl; exact List.mem_map.mp hl

end Codes

/-! ## The forms of a rotated content -/

section Forms

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen}
  {s V : Record} {fi : ℕ} {fm : BVForm} {p : ℕ}

theorem faceContent_eq_getElem {r : Record} {f : ℕ} (hf : f < r.faces.length) :
    Record.faceContent r f = (r.faces[f]'hf).2.2 := by
  unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hf]

/-- **The runs of another stored form pass to the record with the rotated content.** -/
theorem Record.RotFormShape.formRuns_old (Sh : Record.RotFormShape Cat ops s V fi fm p) (htr : Cat.TransColour)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (hcovs : s.Covered Cat K)
    (hclt : ∀ f < s.faces.length, Record.faceContent s f < s.exprs.length)
    {h : BVForm} (hna : h.node < s.exprs.length) (hma : h.map < s.exprs.length) (hne : h.node ≠ fm.node)
    (H : Record.FormRuns Cat K s h) : Record.FormRuns Cat K V h := by
  obtain ⟨back, fwd, bBack, bFwd, NewM, NewC, H⟩ := H
  have hB' : Backward V.program := by rw [Sh.prog]; exact Sh.grow.backward
  have hE' : ∀ e ∈ s.exprs, e.NodesBelow V.program.length := by rw [Sh.prog]; exact Sh.grow.exprsBelow
  have X := formRunsX_lift_lt htr hCat hNew hK Sh.grow hcovs Sh.ext hB' hE' Sh.shared hma hna
    (formRunsX_of_formRunsE H)
  refine ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
    (codes_lift hCat hK Sh.grow hcovs Sh.ext hma H.codes) ?_⟩
  intro e he f hf hcf e' he'
  rw [Sh.tagged _ hma] at he
  rw [Sh.len] at hf
  by_cases hfi : f = fi
  · subst hfi
    rw [Sh.contentV] at he'
    obtain ⟨Y, C, hY⟩ := Sh.tagW
    rw [hY, markers_rotE] at he'
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he'
    have hne' : Record.faceContent s f ≠ h.node := by rw [Sh.contentW]; exact Ne.symm hne
    exact H.codesOther e he f hf hne' e₀ (by rw [Sh.contentW]; exact he₀)
  · rw [Sh.contentO f hfi] at hcf he'
    rw [Sh.tagged _ (hclt f hf)] at he'
    exact H.codesOther e he f hf hcf e' he'

/-- **The runs of the rotated form**, from runs of its map and of its node on their expansions whose map carries
the codes of the old map, at a record whose contents are distinct. -/
theorem Record.RotFormShape.formRuns_new (Sh : Record.RotFormShape Cat ops s V fi fm p)
    (hcf : (s.faces.map fun f => f.2.2).Nodup)
    (hclt : ∀ f < s.faces.length, Record.faceContent s f < s.exprs.length) (hma : fm.map < s.exprs.length)
    (H : Record.FormRuns Cat K s fm)
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K V (Record.nodeTagged Cat K V (s.exprs.length + 3))
      (Record.nodeTagged Cat K V (s.exprs.length + 4)) back fwd bBack bFwd NewM NewC)
    (hca : codesAt (Record.nodeTagged Cat K V (s.exprs.length + 3)) 0 =
      codesAt (Record.nodeTagged Cat K V fm.map) 0) :
    Record.FormRuns Cat K V (rotateForm ops s fm p) := by
  obtain ⟨b₀, f₀, bb₀, bf₀, nm₀, nc₀, H⟩ := H
  have hcm : codesAt (Record.nodeTagged Cat K V (s.exprs.length + 3)) 0 =
      codesAt (Record.nodeTagged Cat K s fm.map) 0 := by rw [hca, Sh.tagged _ hma]
  refine ⟨back, fwd, bBack, bFwd, NewM, NewC, formRunsE_of_formRunsX X rfl rfl rfl rfl rfl rfl (fun _ => Iff.rfl)
    ?_ ?_⟩
  · exact (codes_inj_iff_nodup _).mpr (by rw [hcm]; exact (codes_inj_iff_nodup _).mp H.codes)
  · intro e he f hf hcf' e' he'
    have hl := mem_codesAt_of_marker he
    rw [hcm] at hl
    obtain ⟨e₀, he₀, hc₀⟩ := marker_of_mem_codesAt hl
    rw [Sh.len] at hf
    have hfi : f ≠ fi := by
      rintro rfl
      exact hcf' Sh.contentV
    rw [Sh.contentO f hfi] at he'
    rw [Sh.tagged _ (hclt f hf)] at he'
    have hne : Record.faceContent s f ≠ fm.node := by
      rw [← Sh.contentW, faceContent_eq_getElem hf, faceContent_eq_getElem Sh.hfi]
      intro heq
      have := (List.Nodup.getElem_inj_iff hcf (i := f) (j := fi) (hi := by simpa using hf)
        (hj := by simpa using Sh.hfi)).mp (by simpa using heq)
      exact hfi this
    rw [← hc₀]
    exact H.codesOther e₀ he₀ f hf hne e' he'

end Forms

end SymPlGH.Paper.Section14Record
