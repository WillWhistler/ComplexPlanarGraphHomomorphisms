module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeStageStart
public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsJuxt

/-!
# The unshaded bigon on records: the juxtaposition and the closing of the merged content (Lemma 14.23, `Boxes`)

The juxtaposition of the contents of two faces, the second face then taken out (`Record.FaceAt.juxt`), keeps the
invariants of the expressions, and the new content is read along the two readings one after the other. A closing of a
content against an item followed by its dual keeps them, and the two items leave the reading (`Record.FaceAt.close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The items of a content read along a reading pass to a record with the same program, expressions, forms and
content of the face.** -/
theorem Record.FaceAt.congr {s s' : Record} {fi fi' : ℕ} {L : List RItem} {W : RItem → Word}
    (h : s.FaceAt K fi L W) (hp : s'.program = s.program) (he : s'.exprs = s.exprs) (hf : s'.forms = s.forms)
    (hc : s'.contentOf fi' = s.contentOf fi) : s'.FaceAt K fi' L W := by
  obtain ⟨fm, hfo, S, G, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨fm, ?_, S, G, by rw [exprLegs_eq_of K hp he]; exact h₁, by rw [exprLegs_eq_of K hp he]; exact h₂,
    by rw [hp]; exact h₃, by rw [hp]; exact h₄⟩
  unfold Record.formOfNode at hfo ⊢
  rw [hc, hf]; exact hfo

theorem exprTypedFrom_congr_pe {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs) {n : ℕ}
    (h : r.ExprTypedFrom K n) : r'.ExprTypedFrom K n := by
  intro i hi hn
  have hi' : i < r.exprs.length := he ▸ hi
  have e : r'.exprs[i] = r.exprs[i]'hi' := List.getElem_of_eq he hi
  have := h i hi' hn
  rw [e]
  simp only [nodeValue_eq_of K hp he]
  exact this

/-- The juxtaposition writes the program and the expressions of `wlpJuxtStep`. -/
theorem Record.mgJuxt_wlp (ops : KitFormOps K Kt letters bank Gen) {s : Record} {fB fD : ℕ} {f₁ f₂ : BVForm}
    (hfo₁ : s.formOfNode (s.contentOf fB) = some f₁) (hfo₂ : s.formOfNode (s.contentOf fD) = some f₂) :
    (s.mgJuxt ops fB fD).program = (wlpJuxtStep ops s f₁ f₂).1.program ∧
      (s.mgJuxt ops fB fD).exprs = (wlpJuxtStep ops s f₁ f₂).1.exprs := by
  unfold Record.mgJuxt
  rw [hfo₁, hfo₂]
  exact ⟨rfl, rfl⟩

theorem contentOf_ne_of {s : Record} (hnd : (s.faces.map fun f => f.2.2).Nodup) {fB fD : ℕ}
    (hfB : fB < s.faces.length) (hfD : fD < s.faces.length) (hBD : fB ≠ fD) : s.contentOf fB ≠ s.contentOf fD := by
  unfold Record.contentOf
  rw [List.getD_eq_getElem _ _ hfB, List.getD_eq_getElem _ _ hfD]
  intro e
  exact hBD ((List.Nodup.getElem_inj_iff hnd (i := fB) (j := fD) (hi := by simpa using hfB)
    (hj := by simpa using hfD)).mp (by simpa using e))

/-- **The juxtaposition of two contents, the second face taken out**, keeps the invariants, and the new content is
read along the two readings. -/
theorem Record.FaceAt.juxt {s : Record} {W : RItem → Word} (hg : s.GState K Kt letters bank Gen)
    (hdim : K.A.dim = Kt.dim) (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen)
    (hbl : ∀ σ b, bank σ b → (K.wire b).1 ∈ letters) {fB fD : ℕ} (hfB : fB < s.faces.length)
    (hfD : fD < s.faces.length) (hBD : fB ≠ fD) {L₁ L₂ : List RItem} (h₁ : s.FaceAt K fB L₁ W)
    (h₂ : s.FaceAt K fD L₂ W) :
    ((s.mgJuxt ops fB fD).dropFace fD).GState K Kt letters bank Gen ∧
      ((s.mgJuxt ops fB fD).dropFace fD).FaceAt K (shiftIdx fD fB) (L₁ ++ L₂) W ∧
      (∃ more, (s.mgJuxt ops fB fD).program = s.program ++ more) ∧
      (∃ new, (s.mgJuxt ops fB fD).exprs = s.exprs ++ new) ∧
      (∃ c, (s.mgJuxt ops fB fD).faces = s.faces.modify fB (fun f => (f.1, f.2.1, c))) ∧
      (∀ i < s.exprs.length, nodeValue K (s.mgJuxt ops fB fD) i = nodeValue K s i) := by
  obtain ⟨f₁, hfo₁, S₁, G₁, hc₁, hm₁, hF₁, hG₁⟩ := h₁
  obtain ⟨f₂, hfo₂, S₂, G₂, hc₂, hm₂, hF₂, hG₂⟩ := h₂
  obtain ⟨hmem₁, hn₁⟩ := Record.formOfNode_mem_node hfo₁
  obtain ⟨hmem₂, hn₂⟩ := Record.formOfNode_mem_node hfo₂
  have h12 : f₁.node ≠ f₂.node := by
    rw [hn₁, hn₂]; exact contentOf_ne_of hg.contentsFree.1 hfB hfD hBD
  obtain ⟨wO, wL, ⟨wS, wM⟩, wT⟩ := juxtStep_typed ops hg.old (hg.sound f₁ hmem₁) (hg.sound f₂ hmem₂)
    (hg.banks f₁ hmem₁).1 (hg.banks f₁ hmem₁).2 (hg.banks f₂ hmem₂).1 (hg.banks f₂ hmem₂).2 hc₁ hm₁ hc₂ hm₂
  obtain ⟨ep, ee⟩ := Record.mgJuxt_wlp ops hfo₁ hfo₂
  have hO := oldExprs_congr_pe ep ee wO
  have hL : (s.mgJuxt ops fB fD).exprLegs K (s.exprs.length + 4) = some ([], G₁.flatten ++ G₂.flatten) := by
    rw [exprLegs_eq_of K ep ee]; exact wL
  have hM : ∃ S', (s.mgJuxt ops fB fD).exprLegs K (s.exprs.length + 3) = some (S', G₁.flatten ++ G₂.flatten) :=
    ⟨wS, by rw [exprLegs_eq_of K ep ee]; exact wM⟩
  have hT := exprTypedFrom_congr_pe ep ee wT
  obtain ⟨j1, -, j3, j4, j5⟩ := hg.mgJuxt_step hdim ops M hbl hfB hfD hBD hfo₁ hfo₂ hO hL hM hT
  obtain ⟨more, es, hshape, -, -, hkeep, -⟩ :=
    Record.mgJuxt_spec hg.old.detached hdim ops M hbl (hg.faceRot hfB hfo₁) (hg.faceRot hfD hfo₂) hg.ne h12
  set D := (s.mgJuxt ops fB fD).dropFace fD with hD
  have hDp : D.program = s.program ++ more := by rw [j3, hshape]
  have hJ : mgJForm ops s f₁ f₂ ∈ D.forms := by
    rw [j5]
    exact List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hmem₁, by simpa using h12⟩, by simp⟩
  have hcon : D.contentOf (shiftIdx fD fB) = s.exprs.length + 4 := by
    show (D.faces.getD (shiftIdx fD fB) ([], [], 0)).2.2 = _
    rw [j4, getD_eraseIdx_shift _ _ hBD, List.getD_eq_getElem _ _ (by simpa using hfB), List.getElem_modify]
    simp
  have hin : ∀ l ∈ G₁ ++ G₂, ∀ x ∈ l, x.InProgram s.program ∧ x.word s.program ≠ [] := by
    intro l hl x hx
    rcases List.mem_append.mp hl with hl | hl
    · exact hG₁ l hl x hx
    · exact hG₂ l hl x hx
  refine ⟨j1, ⟨mgJForm ops s f₁ f₂, ?_, wS, G₁ ++ G₂, ?_, ?_, ?_, ?_⟩, ⟨more, by rw [hshape]⟩, ⟨es, by rw [hshape]⟩,
    ⟨_, by rw [hshape]⟩, hkeep⟩
  · rw [hcon]; exact Record.FaceAt.formOfNode_of_mem j1.formsNodup.1 hJ
  · show D.exprLegs K (s.exprs.length + 4) = _
    rw [List.flatten_append]; exact hL
  · show D.exprLegs K (s.exprs.length + 3) = _
    rw [List.flatten_append]; exact (exprLegs_eq_of K ep ee (s.exprs.length + 3)).trans wM
  · rw [hDp]
    exact forall₂_words_append (forall₂_app hF₁ hF₂) fun l hl x hx => (hin l hl x hx).1
  · rw [hDp]; exact items_append_prog hin

/-- A closing of the content on records is the closing of `Record.sbClose`. -/
theorem Record.mgClose_eq_sbClose (s : Record) (fi pos p : ℕ) (inv : Bool) :
    s.mgClose fi pos p inv = s.sbClose fi pos p inv := by
  cases inv <;> rfl

/-- **A closing of a content against an item followed by its dual keeps the invariants**, and the two items leave the
reading. -/
theorem Record.FaceAt.close {s : Record} {W : RItem → Word} (hg : s.GState K Kt letters bank Gen)
    (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) (M : MapClosure K.A.dim letters Gen) {fi : ℕ}
    (hfi : fi < s.faces.length) {A B : List RItem} {x y : RItem} (h : s.FaceAt K fi (A ++ x :: y :: B) W)
    {p : ℕ} (hp : p < s.program.length) (dual : Bool) (hx : W x = closeWord s.program p dual)
    (hy : W y = WordNode.dualWord (closeWord s.program p dual)) :
    (s.mgClose fi (A.flatMap W).length p dual).GState K Kt letters bank Gen ∧
      (s.mgClose fi (A.flatMap W).length p dual).FaceAt K fi (A ++ B) W ∧
      (∃ more, (s.mgClose fi (A.flatMap W).length p dual).program = s.program ++ more) ∧
      (∃ new, (s.mgClose fi (A.flatMap W).length p dual).exprs = s.exprs ++ new) ∧
      (s.mgClose fi (A.flatMap W).length p dual).faces =
        s.faces.modify fi (fun f => (f.1, f.2.1, s.exprs.length + 1)) ∧
      (∀ i < s.exprs.length, nodeValue K (s.mgClose fi (A.flatMap W).length p dual) i = nodeValue K s i) ∧
      (∀ h ∈ s.forms, h.node ≠ s.contentOf fi → h ∈ (s.mgClose fi (A.flatMap W).length p dual).forms) := by
  obtain ⟨fm, hfo, S, G, hc, hm, hF, hG⟩ := h
  obtain ⟨GA, GB', rfl, hFA, hFB'⟩ := forall₂_groups_split hF
  cases hFB' with
  | cons hgx hF2 =>
  rename_i gx GB''
  cases hF2 with
  | cons hgy hFB =>
  rename_i gy GB
  have hwA : itemsWord s.program GA.flatten = A.flatMap W := by
    rw [Record.FaceAt.itemsWord_flatten]
    clear hFB hc hm hG hF
    induction hFA with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, List.flatten_cons, List.flatMap_cons, h, ih]
  have e : (GA ++ gx :: gy :: GB).flatten = GA.flatten ++ (gx ++ gy) ++ GB.flatten := by simp
  rw [e] at hc hm
  have hsw := sbClose_swap hfi hfo (A.flatMap W).length p dual
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hg.sbClose_step hdim PL M hfi hfo hp dual hc hm (by rw [hwA])
    (by rw [hgx, hx]) (by rw [hgy, hy])
  obtain ⟨⟨more, hmore⟩, hex⟩ := hsw.extends_
  have hnode : fm.node = s.contentOf fi := (Record.formOfNode_mem_node hfo).2
  rw [Record.mgClose_eq_sbClose]
  have hinG : ∀ l ∈ GA ++ GB, l ∈ GA ++ gx :: gy :: GB := by
    intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact List.mem_append_left _ hl
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))
  refine ⟨c1, ⟨_, c2, S, GA ++ GB, ?_, ?_, ?_, ?_⟩, ⟨more, hmore⟩, ⟨_, hsw.exprs⟩, c6, fun i hi => ?_,
    fun h hh hne => ?_⟩
  · rw [List.flatten_append]; exact c3
  · rw [List.flatten_append]; exact c4
  · rw [hmore]
    exact forall₂_words_append (forall₂_app hFA hFB) fun l hl x hx => (hG l (hinG l hl) x hx).1
  · rw [hmore]; exact items_append_prog fun l hl x hx => hG l (hinG l hl) x hx
  · exact nodeValue_extend hg.old.detached hsw.extends_ hg.old.backward hg.old.below i hi
  · rw [hsw.forms]
    exact List.mem_map.mpr ⟨h, hh, by rw [if_neg (by rw [hnode]; exact hne)]⟩

end SymPlGH.Paper.Section14Record
