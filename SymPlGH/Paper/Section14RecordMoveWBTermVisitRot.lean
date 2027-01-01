module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitRec
public import SymPlGH.Paper.Section14RecordMoveM2InvExprs
public import SymPlGH.Paper.Section14RecordPushExprs

/-!
# The unshaded bigon on records: the contents rotated and with cups placed, with their forms (Theorem 14.10)

The operations of `Record.cupFace`, `Record.rotFace` and `Record.rotItemFace` on the content of one face, with the
stored form of the content (proof of Lemma 14.23, `Boxes`): the new content has the new sound form, its value is the
old value with the cup placed (`NVal.insertOut`) or rotated (`NVal.rotateOut`), and the earlier nodes keep their
values. A node appended to the program changes no value (`nodeValue_pushWord`), the kit reading a detached tree
through the nodes it refers to.

* `Record.rotItemFace_spec`, `Record.rotItems_spec`: the content rotated by its first items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## Faces and forms -/

namespace Record

@[simp] theorem setContent_exprs (r : Record) (fi c : ℕ) : (r.setContent fi c).exprs = r.exprs := rfl
@[simp] theorem setContent_program (r : Record) (fi c : ℕ) : (r.setContent fi c).program = r.program := rfl
@[simp] theorem setContent_forms (r : Record) (fi c : ℕ) : (r.setContent fi c).forms = r.forms := rfl
@[simp] theorem setForm_exprs (r : Record) (c : ℕ) (g : BVForm) : (r.setForm c g).exprs = r.exprs := rfl
@[simp] theorem setForm_program (r : Record) (c : ℕ) (g : BVForm) : (r.setForm c g).program = r.program := rfl
@[simp] theorem setForm_faces (r : Record) (c : ℕ) (g : BVForm) : (r.setForm c g).faces = r.faces := rfl
@[simp] theorem pushWord_exprs (r : Record) (n : WordNode ℕ ℕ) : (r.pushWord n).exprs = r.exprs := rfl
@[simp] theorem pushWord_faces (r : Record) (n : WordNode ℕ ℕ) : (r.pushWord n).faces = r.faces := rfl
@[simp] theorem pushWord_forms (r : Record) (n : WordNode ℕ ℕ) : (r.pushWord n).forms = r.forms := rfl
@[simp] theorem pushWord_program (r : Record) (n : WordNode ℕ ℕ) : (r.pushWord n).program = r.program ++ [n] := rfl

theorem pushExprs_faces (r : Record) : ∀ es : List ENode, (r.pushExprs es).faces = r.faces
  | [] => rfl
  | e :: es => (pushExprs_faces (r.pushExpr e) es).trans rfl

theorem pushExprs_forms (r : Record) : ∀ es : List ENode, (r.pushExprs es).forms = r.forms
  | [] => rfl
  | e :: es => (pushExprs_forms (r.pushExpr e) es).trans rfl

end Record

/-- The values of a record do not depend on its faces and forms. -/
theorem nodeValue_eq_of (K : RecordKit) {r r' : Record} (hp : r'.program = r.program) (he : r'.exprs = r.exprs)
    (i : ℕ) : nodeValue K r' i = nodeValue K r i := by
  simp only [nodeValue, hp, he]

/-- A form is sound whatever the faces and forms. -/
theorem Record.FormSoundAt.of_eq {r r' : Record} {f : BVForm} (h : r.FormSoundAt K Kt f)
    (hp : r'.program = r.program) (he : r'.exprs = r.exprs) : r'.FormSoundAt K Kt f := by
  obtain ⟨hn, hm, hs, hf⟩ := h
  refine ⟨he ▸ hn, he ▸ hm, ?_⟩
  rw [nodeValue_eq_of K hp he, nodeValue_eq_of K hp he]
  exact ⟨hs, hf⟩

/-- **A node appended to the program changes no value** of a record whose program refers backwards and whose
expressions refer to it, for a kit reading the detached trees through their nodes. -/
theorem nodeValue_pushWord (hK : K.DetachedLocal) {r : Record} (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) (n : WordNode ℕ ℕ) (i : ℕ) :
    nodeValue K (r.pushWord n) i = nodeValue K r i := by
  simp only [nodeValue, Record.pushWord_program, Record.pushWord_exprs]
  rw [valuesFrom_append K hK r.program [n] hB [] r.exprs hbelow]

theorem Record.FormSoundAt.pushWord (hK : K.DetachedLocal) {r : Record} (hB : Backward r.program)
    (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) (n : WordNode ℕ ℕ) {f : BVForm}
    (h : r.FormSoundAt K Kt f) : (r.pushWord n).FormSoundAt K Kt f := by
  obtain ⟨hn, hm, hs, hf⟩ := h
  refine ⟨hn, hm, ?_⟩
  rw [nodeValue_pushWord hK hB hbelow, nodeValue_pushWord hK hB hbelow]
  exact ⟨hs, hf⟩

/-! ## The rotation of the content of one face -/

/-- The content of a face after its content is set. -/
theorem Record.contentOf_setContent (r : Record) {fi : ℕ} (hfi : fi < r.faces.length) (c : ℕ) :
    (r.setContent fi c).contentOf fi = c := by
  simp only [Record.contentOf, Record.setContent]
  rw [List.getD_eq_getElem _ _ (by simpa using hfi), List.getElem_modify_eq]

/-- **The form found for a node after the form of another node is replaced**: the new form, when no other form is of
its node. -/
theorem Record.formOfNode_setForm (r : Record) {c : ℕ} {g : BVForm} (hc : ∃ h ∈ r.forms, h.node = c)
    (hg : ∀ h ∈ r.forms, h.node ≠ g.node) : (r.setForm c g).formOfNode g.node = some g := by
  unfold Record.formOfNode Record.setForm
  simp only
  rw [List.find?_map]
  have e : (r.forms.find? ((fun fm : BVForm => decide (fm.node = g.node)) ∘
      fun h => if h.node = c then g else h)) = r.forms.find? fun h => decide (h.node = c) := by
    refine List.find?_congr rfl fun h hh => ?_
    simp only [Function.comp_apply]
    by_cases hc' : h.node = c
    · simp [hc']
    · simp [hc', hg h hh]
  rw [e]
  obtain ⟨h₀, hh₀, hh₀c⟩ := hc
  cases hf : r.forms.find? (fun h => decide (h.node = c)) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    exact hf h₀ hh₀ (by simp [hh₀c])
  | some h₁ =>
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    simp [this]

/-- **The target of the new map of a rotation**: the old target without the rotated letters, then the dual of the
string of the node `p` it was rotated across. -/
theorem rotateNodes_map_tgt (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {r : Record}
    {fm : BVForm} (hm : fm.map < r.exprs.length) (hR : OptBank bank true fm.right) {p : ℕ}
    (hQ : MagicBlocks.OnWord letters (r.program.word p)) :
    (nodeValue K (r.pushExprs (rotateNodes ops r fm p (r.program.word p).length)) (r.exprs.length + 3)).tgt =
      (nodeValue K r fm.map).tgt.drop (r.program.word p).length ++ WordNode.dualWord (r.program.word p) := by
  set n := r.exprs.length with hn
  set eR := rotSideNode ops true (r.program.word p) p fm.right
  set eL := rotSideNode ops false (r.program.word p) p fm.left
  set eM : ENode := .rotMap n (n + 1) fm.map (r.program.word p).length
  have hsplit : rotateNodes ops r fm p (r.program.word p).length =
      [eR, eL, eM] ++ ENode.scalar (ops.rotConst fm.right fm.left (r.program.word p)) (n + 2) ::
        [.rotate fm.node (r.program.word p).length] := rfl
  have e₃ := nodeValue_pushExprs_mid K r [eR, eL, eM] (ENode.scalar (ops.rotConst fm.right fm.left (r.program.word p))
    (n + 2)) [.rotate fm.node (r.program.word p).length]
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e₃
  rw [hsplit, show n + 3 = r.exprs.length + (0 + 1 + 1 + 1) by omega]
  simp only [List.cons_append, List.nil_append]
  rw [e₃]
  show (NVal.smul _ (nodeValue K (r.pushExprs [eR, eL, eM]) (n + 2))).tgt = _
  simp only [NVal.smul]
  have e₂ := nodeValue_pushExprs_mid K r [eR, eL] eM []
  simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e₂
  rw [show n + 2 = r.exprs.length + (0 + 1 + 1) by omega, e₂]
  have hTR : nodeValue K (r.pushExprs [eR, eL]) n = eR.value K r.program (nodeValue K r) := by
    have e := nodeValue_pushExprs_mid K r [] eR [eL]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at e
    exact e
  obtain ⟨-, tR, -, -, -⟩ := rotSide_spec ops M true hQ rfl (nodeValue K r) hR
  show (ENode.value K r.program (nodeValue K (r.pushExprs [eR, eL])) eM).tgt = _
  simp only [eM, ENode.value]
  rw [hTR, tR, nodeValue_pushExprs_lt K r _ hm, List.take_left]

/-- **The content of a face rotated across the string of a node**, with its form (`formSound_rotateNodes`): the new
content is the node `|r.exprs| + 4`, with the new sound form found for it; its value is the old content rotated by
`|P|` letters; the earlier nodes keep their values; the program is kept, the form of the old content replaced. -/
theorem Record.rotFace_spec (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {r : Record} {fi : ℕ}
    (hfi : fi < r.faces.length) {fm : BVForm} (hfo : r.formOfNode (r.contentOf fi) = some fm)
    (hfm : fm ∈ r.forms) (hnodes : ∀ h ∈ r.forms, h.node < r.exprs.length) (hf : r.FormSoundAt K Kt fm)
    (hR : OptBank bank true fm.right) (hL : OptBank bank false fm.left) {p : ℕ} {P R : Word}
    (hp : r.program.word p = WordNode.dualWord P) (hQ : MagicBlocks.OnWord letters (r.program.word p))
    (hv : (nodeValue K r fm.node).tgt = P ++ R) (hJ : (nodeValue K r fm.map).tgt = P ++ R) :
    (r.rotFace ops fi p P.length).contentOf fi = r.exprs.length + 4 ∧
      (r.rotFace ops fi p P.length).formOfNode (r.exprs.length + 4) = some (rotateForm ops r fm p) ∧
      (r.rotFace ops fi p P.length).FormSoundAt K Kt (rotateForm ops r fm p) ∧
      nodeValue K (r.rotFace ops fi p P.length) (r.exprs.length + 4) =
        NVal.rotateOut P.length (nodeValue K r (r.contentOf fi)) ∧
      (∀ i < r.exprs.length, nodeValue K (r.rotFace ops fi p P.length) i = nodeValue K r i) ∧
      (r.rotFace ops fi p P.length).exprs = r.exprs ++ rotateNodes ops r fm p P.length ∧
      (r.rotFace ops fi p P.length).program = r.program ∧
      (r.rotFace ops fi p P.length).forms =
        r.forms.map (fun h => if h.node = fm.node then rotateForm ops r fm p else h) ∧
      (r.rotFace ops fi p P.length).faces = r.faces.modify fi (fun f => (f.1, f.2.1, r.exprs.length + 4)) ∧
      ((∀ s b, bank s b → (K.wire b).1 ∈ letters) → Gen (nodeValue K r fm.map) →
        Gen (nodeValue K (r.rotFace ops fi p P.length) (r.exprs.length + 3))) := by
  have hnode : fm.node = r.contentOf fi := by
    have := List.find?_some hfo
    simpa using this
  obtain ⟨hs, hval, hgen⟩ := formSound_rotateNodes hdim PL ops M hf hR hL hp hQ hv hJ
  set r₁ := r.pushExprs (rotateNodes ops r fm p P.length) with hr₁
  have hprog₁ : r₁.program = r.program := Record.pushExprs_program r _
  have hex₁ : r₁.exprs = r.exprs ++ rotateNodes ops r fm p P.length := Record.pushExprs_exprs r _
  have hrot : r.rotFace ops fi p P.length =
      (r₁.setContent fi (r.exprs.length + 4)).setForm fm.node (rotateForm ops r fm p) := by
    unfold Record.rotFace; rw [hfo]
  have hp' : (r.rotFace ops fi p P.length).program = r.program := by rw [hrot]; exact hprog₁
  have he' : (r.rotFace ops fi p P.length).exprs = r.exprs ++ rotateNodes ops r fm p P.length := by
    rw [hrot]; exact hex₁
  have hv' : ∀ i, nodeValue K (r.rotFace ops fi p P.length) i = nodeValue K r₁ i := fun i =>
    nodeValue_eq_of K (hp'.trans hprog₁.symm) (he'.trans hex₁.symm) i
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, he', hp', ?_, ?_, fun hb g => ?_⟩
  · rw [hrot]
    show (r₁.setContent fi (r.exprs.length + 4)).contentOf fi = _
    exact Record.contentOf_setContent _ (by rw [hr₁, Record.pushExprs_faces]; exact hfi) _
  · rw [hrot]
    refine Record.formOfNode_setForm _ ⟨fm, by rw [Record.setContent_forms, hr₁, Record.pushExprs_forms]; exact hfm,
      rfl⟩ fun h hh => ?_
    rw [Record.setContent_forms, hr₁, Record.pushExprs_forms] at hh
    show h.node ≠ r.exprs.length + 4
    have := hnodes h hh
    omega
  · exact hs.of_eq (hp'.trans hprog₁.symm) (he'.trans hex₁.symm)
  · rw [hv', hval, hnode]
  · rw [hv', hr₁, nodeValue_pushExprs_lt K r _ hi]
  · rw [hrot]; show r₁.forms.map _ = _; rw [hr₁, Record.pushExprs_forms]
  · rw [hrot]; show (r₁.faces.modify fi _) = _; rw [hr₁, Record.pushExprs_faces]
  · rw [hv']; exact hgen hb g

/-! ## A cup placed in the content of one face -/

/-- **A cup placed in the content of a face**, with its form (`formSound_placeCup`): the new content is the node
`|r.exprs| + 1`, with the new sound form found for it and the same wires; its value is the old content with the cup
of the string of `P` inserted at the letter `pos`; the earlier nodes keep their values. -/
theorem Record.cupFace_spec (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters) {r : Record} {fi : ℕ}
    (hfi : fi < r.faces.length) {fm : BVForm} (hfo : r.formOfNode (r.contentOf fi) = some fm)
    (hfm : fm ∈ r.forms) (hnodes : ∀ h ∈ r.forms, h.node < r.exprs.length) (hf : r.FormSoundAt K Kt fm)
    {P pos : ℕ} (hY : MagicBlocks.OnWord letters (r.program.word P)) {Y₁ Y₂ : Word} (hpos : Y₁.length = pos)
    (hv : (nodeValue K r fm.node).tgt = Y₁ ++ Y₂) (hJ : (nodeValue K r fm.map).tgt = (nodeValue K r fm.node).tgt) :
    (r.cupFace P fi pos).contentOf fi = r.exprs.length + 1 ∧
      (r.cupFace P fi pos).formOfNode (r.exprs.length + 1) =
        some ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩ ∧
      (r.cupFace P fi pos).FormSoundAt K Kt ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩ ∧
      nodeValue K (r.cupFace P fi pos) (r.exprs.length + 1) =
        NVal.insertOut pos (NVal.cupOf (r.program.word P)) (nodeValue K r (r.contentOf fi)) ∧
      nodeValue K (r.cupFace P fi pos) r.exprs.length =
        NVal.insertOut pos (NVal.cupOf (r.program.word P)) (nodeValue K r fm.map) ∧
      (∀ i < r.exprs.length, nodeValue K (r.cupFace P fi pos) i = nodeValue K r i) ∧
      (r.cupFace P fi pos).exprs = r.exprs ++ [.placeCup P fm.map pos, .placeCup P fm.node pos] ∧
      (r.cupFace P fi pos).program = r.program ∧
      (r.cupFace P fi pos).forms =
        r.forms.map (fun h => if h.node = fm.node then ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩ else h) ∧
      (r.cupFace P fi pos).faces = r.faces.modify fi (fun f => (f.1, f.2.1, r.exprs.length + 1)) := by
  have hnode : fm.node = r.contentOf fi := by
    have := List.find?_some hfo
    simpa using this
  have hn : fm.node < r.exprs.length := hf.1
  have hs := formSound_placeCup hdim PL hf P hY hv hJ
  rw [hpos] at hs
  set es : List ENode := [.placeCup P fm.map pos, .placeCup P fm.node pos]
  set r₁ := r.pushExprs es with hr₁
  have hprog₁ : r₁.program = r.program := Record.pushExprs_program r _
  have hex₁ : r₁.exprs = r.exprs ++ es := Record.pushExprs_exprs r _
  have hr : r.cupFace P fi pos =
      (r₁.setContent fi (r.exprs.length + 1)).setForm fm.node ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩ := by
    unfold Record.cupFace; rw [hfo]
  have hp' : (r.cupFace P fi pos).program = r.program := by rw [hr]; exact hprog₁
  have he' : (r.cupFace P fi pos).exprs = r.exprs ++ es := by rw [hr]; exact hex₁
  have hv' : ∀ i, nodeValue K (r.cupFace P fi pos) i = nodeValue K r₁ i := fun i =>
    nodeValue_eq_of K (hp'.trans hprog₁.symm) (he'.trans hex₁.symm) i
  have hpush : r₁ = (r.pushExpr (.placeCup P fm.map pos)).pushExpr (.placeCup P fm.node pos) := rfl
  have v₀ : nodeValue K r₁ r.exprs.length = NVal.insertOut pos (NVal.cupOf (r.program.word P)) (nodeValue K r fm.map) := by
    rw [hpush, nodeValue_pushExpr_lt K _ _ (by simp), nodeValue_pushExpr_last]; rfl
  have v₁ : nodeValue K r₁ (r.exprs.length + 1) =
      NVal.insertOut pos (NVal.cupOf (r.program.word P)) (nodeValue K r fm.node) := by
    rw [hpush, show r.exprs.length + 1 = (r.pushExpr (.placeCup P fm.map pos)).exprs.length by simp,
      nodeValue_pushExpr_last]
    show NVal.insertOut pos (NVal.cupOf (r.program.word P)) (nodeValue K (r.pushExpr _) fm.node) = _
    rw [nodeValue_pushExpr_lt K r _ hn]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i hi => ?_, he', hp', ?_, ?_⟩
  · rw [hr]
    show (r₁.setContent fi (r.exprs.length + 1)).contentOf fi = _
    exact Record.contentOf_setContent _ (by rw [hr₁, Record.pushExprs_faces]; exact hfi) _
  · rw [hr]
    refine Record.formOfNode_setForm _ ⟨fm, by rw [Record.setContent_forms, hr₁, Record.pushExprs_forms]; exact hfm,
      rfl⟩ fun h hh => ?_
    rw [Record.setContent_forms, hr₁, Record.pushExprs_forms] at hh
    show h.node ≠ r.exprs.length + 1
    have := hnodes h hh
    omega
  · exact hs.of_eq (hp'.trans hprog₁.symm) (he'.trans hex₁.symm)
  · rw [hv', v₁, hnode]
  · rw [hv', v₀]
  · rw [hv', hr₁, nodeValue_pushExprs_lt K r _ hi]
  · rw [hr]; show r₁.forms.map _ = _; rw [hr₁, Record.pushExprs_forms]
  · rw [hr]; show (r₁.faces.modify fi _) = _; rw [hr₁, Record.pushExprs_faces]

/-! ## The content rotated by its first item -/

/-- The dual of a one-letter word is the letter with the other orientation. -/
theorem dualWord_single (a : Letter) : WordNode.dualWord [a] = [(a.1, !a.2)] := rfl

/-- The form of the content rotated by its first item, whose string is `P`. -/
def rotItemForm (ops : KitFormOps K Kt letters bank Gen) (n : ℕ) (fm : BVForm) (P : Word) : BVForm :=
  ⟨n + 4, fm.right.map (ops.rotWire true (WordNode.dualWord P)), fm.left.map (ops.rotWire false (WordNode.dualWord P)),
    n + 3⟩

/-- **The content of a face rotated by its first item** `it` (proof of Lemma 14.23, `Boxes`): the new content is the
node `|r.exprs| + 4` with the sound form `rotItemForm`, its value the old content rotated by the letters of `it`;
at most one node is appended to the program (the dual of the node of the item, or the turned letter); the earlier
nodes keep their values. -/
theorem Record.rotItemFace_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {r : Record}
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) {fi : ℕ}
    (hfi : fi < r.faces.length) {fm : BVForm} (hfo : r.formOfNode (r.contentOf fi) = some fm)
    (hfm : fm ∈ r.forms) (hnodes : ∀ h ∈ r.forms, h.node < r.exprs.length) (hf : r.FormSoundAt K Kt fm)
    (hR : OptBank bank true fm.right) (hL : OptBank bank false fm.left) {it : Item}
    (hin : it.InProgram r.program)
    (hwire : ∀ a, it = .wire a → a.1 ∈ letters) {R : Word}
    (hv : (nodeValue K r fm.node).tgt = it.word r.program ++ R)
    (hJ : (nodeValue K r fm.map).tgt = it.word r.program ++ R) :
    (r.rotItemFace ops fi it).contentOf fi = r.exprs.length + 4 ∧
      (r.rotItemFace ops fi it).formOfNode (r.exprs.length + 4) =
        some (rotItemForm ops r.exprs.length fm (it.word r.program)) ∧
      (r.rotItemFace ops fi it).FormSoundAt K Kt (rotItemForm ops r.exprs.length fm (it.word r.program)) ∧
      nodeValue K (r.rotItemFace ops fi it) (r.exprs.length + 4) =
        NVal.rotateOut (it.word r.program).length (nodeValue K r (r.contentOf fi)) ∧
      (∀ i < r.exprs.length, nodeValue K (r.rotItemFace ops fi it) i = nodeValue K r i) ∧
      (r.rotItemFace ops fi it).exprs.length = r.exprs.length + 5 ∧
      (∃ more : WordProgram, more.length ≤ 1 ∧ (r.rotItemFace ops fi it).program = r.program ++ more) ∧
      (r.rotItemFace ops fi it).forms = r.forms.map
        (fun h => if h.node = fm.node then rotItemForm ops r.exprs.length fm (it.word r.program) else h) ∧
      (r.rotItemFace ops fi it).faces = r.faces.modify fi (fun f => (f.1, f.2.1, r.exprs.length + 4)) ∧
      ((∀ s b, bank s b → (K.wire b).1 ∈ letters) → Gen (nodeValue K r fm.map) →
        Gen (nodeValue K (r.rotItemFace ops fi it) (r.exprs.length + 3))) := by
  -- the facts of a record with a node appended to the program
  have push : ∀ n : WordNode ℕ ℕ, (r.pushWord n).formOfNode ((r.pushWord n).contentOf fi) = some fm ∧
      (r.pushWord n).FormSoundAt K Kt fm ∧ (∀ i, nodeValue K (r.pushWord n) i = nodeValue K r i) := fun n =>
    ⟨hfo, hf.pushWord hK hB hbelow n, nodeValue_pushWord hK hB hbelow n⟩
  rcases it with ⟨p, b⟩ | a
  · have hp : p < r.program.length := hin
    cases b with
    | true =>
      have hP : (Item.node p true).word r.program = WordNode.dualWord (r.program.word p) := rfl
      rw [hP] at hv hJ ⊢
      have hpw : r.program.word p = WordNode.dualWord (WordNode.dualWord (r.program.word p)) :=
        (dualWord_dualWord _).symm
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
        Record.rotFace_spec hdim PL ops M hfi hfo hfm hnodes hf hR hL hpw (hon p hp) hv hJ
      have hlen : (WordNode.dualWord (r.program.word p)).length = (r.program.word p).length := length_dualWord' _
      have hform : rotateForm ops r fm p = rotItemForm ops r.exprs.length fm (WordNode.dualWord (r.program.word p)) := by
        simp only [rotateForm, rotItemForm, dualWord_dualWord]
      simp only [Record.rotItemFace]
      rw [hlen] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
      rw [hform] at h₂ h₃ h₈
      refine ⟨h₁, h₂, h₃, by rw [h₄, hlen], h₅, by rw [h₆]; simp [rotateNodes], ⟨[], by simp, by rw [h₇]; simp⟩, h₈, h₉,
        h₁₀⟩
    | false =>
      have hP : (Item.node p false).word r.program = r.program.word p := rfl
      rw [hP] at hv hJ ⊢
      obtain ⟨hfo₀, hf₀, hv₀⟩ := push (.dual p)
      set r₀ := r.pushWord (.dual p) with hr₀
      have hw₀ : r₀.program.word r.program.length = WordNode.dualWord (r.program.word p) := by
        rw [hr₀, Record.pushWord_program, word_snoc]; rfl
      have hq₀ : MagicBlocks.OnWord letters (r₀.program.word r.program.length) := by
        rw [hw₀]; exact MapClosure.onWord_dual (hon p hp)
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
        Record.rotFace_spec hdim PL ops M (r := r₀) hfi hfo₀ hfm hnodes hf₀ hR hL hw₀ hq₀
          (by rw [hv₀]; exact hv) (by rw [hv₀]; exact hJ)
      have hform : rotateForm ops r₀ fm r.program.length = rotItemForm ops r.exprs.length fm (r.program.word p) := by
        simp only [rotateForm, rotItemForm, hw₀]; rfl
      simp only [Record.rotItemFace]
      rw [hform] at h₂ h₃ h₈
      refine ⟨h₁, h₂, h₃, h₄.trans (by rw [hv₀]; rfl), fun i hi => (h₅ i hi).trans (hv₀ i),
        (by show (r₀.rotFace ops fi r.program.length (r.program.word p).length).exprs.length = _; rw [h₆]
            simp [rotateNodes, hr₀]),
        ⟨[.dual p], by simp, by show (r₀.rotFace ops fi r.program.length (r.program.word p).length).program = _; rw [h₇]; rfl⟩, h₈, h₉, fun hb g => h₁₀ hb (by rw [hv₀]; exact g)⟩
  · have hP : (Item.wire a).word r.program = [a] := rfl
    rw [hP] at hv hJ ⊢
    obtain ⟨hfo₀, hf₀, hv₀⟩ := push (.letter a.1 (!a.2))
    set r₀ := r.pushWord (.letter a.1 (!a.2)) with hr₀
    have hw₀ : r₀.program.word r.program.length = WordNode.dualWord [a] := by
      rw [hr₀, Record.pushWord_program, word_snoc, dualWord_single]; rfl
    have hq₀ : MagicBlocks.OnWord letters (r₀.program.word r.program.length) := by
      rw [hw₀, dualWord_single]
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hwire a rfl
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
      Record.rotFace_spec hdim PL ops M (r := r₀) hfi hfo₀ hfm hnodes hf₀ hR hL hw₀ hq₀
        (by rw [hv₀]; exact hv) (by rw [hv₀]; exact hJ)
    have hform : rotateForm ops r₀ fm r.program.length = rotItemForm ops r.exprs.length fm [a] := by
      simp only [rotateForm, rotItemForm, hw₀]; rfl
    simp only [Record.rotItemFace]
    rw [hform] at h₂ h₃ h₈
    refine ⟨h₁, h₂, h₃, h₄.trans (by rw [hv₀]; rfl), fun i hi => (h₅ i hi).trans (hv₀ i),
      (by show (r₀.rotFace ops fi r.program.length [a].length).exprs.length = _; rw [h₆]
          simp [rotateNodes, hr₀]),
      ⟨[.letter a.1 (!a.2)], by simp, by show (r₀.rotFace ops fi r.program.length [a].length).program = _; rw [h₇]; rfl⟩, h₈, h₉, fun hb g => h₁₀ hb (by rw [hv₀]; exact g)⟩

/-! ## The program after a rotation -/

theorem ENode.nodesBelow_mono {b b' : ℕ} (hb : b ≤ b') : ∀ e : ENode, e.NodesBelow b → e.NodesBelow b'
  | .fixed _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .cup p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .placeCup p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .close _ _ p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .ident p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .fixedMap _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .transport p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .detached t _, h => RTree.nodesBelow_mono hb t h
  | .juxt _ _, _ => trivial
  | .rotate _ _, _ => trivial
  | .apply _ _, _ => trivial
  | .scalar _ _, _ => trivial
  | .mtensor _ _, _ => trivial
  | .mcomp _ _, _ => trivial
  | .bend _ _, _ => trivial
  | .rotMap _ _ _ _, _ => trivial

/-- The nodes of a rotation across the node `p` refer to the program below `b` when `p` does. -/
theorem rotateNodes_below (ops : KitFormOps K Kt letters bank Gen) (r : Record) (fm : BVForm) {p k b : ℕ}
    (hp : p < b) : ∀ e ∈ rotateNodes ops r fm p k, e.NodesBelow b := by
  intro e he
  simp only [rotateNodes, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · cases fm.right <;> exact hp
  · cases fm.left <;> exact hp
  · trivial
  · trivial
  · trivial

/-- **The program and the expressions after a rotation by an item**: the program grows by at most one node and
still refers backwards, writes words of the listed letters, and the expressions refer to it. -/
theorem Record.rotItemFace_prog (ops : KitFormOps K Kt letters bank Gen) {r : Record}
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) (fi : ℕ) {it : Item}
    (hin : it.InProgram r.program) (hwire : ∀ a, it = .wire a → a.1 ∈ letters) :
    Backward (r.rotItemFace ops fi it).program ∧
      (∀ e ∈ (r.rotItemFace ops fi it).exprs, e.NodesBelow (r.rotItemFace ops fi it).program.length) ∧
      (∀ p < (r.rotItemFace ops fi it).program.length,
        MagicBlocks.OnWord letters ((r.rotItemFace ops fi it).program.word p)) ∧
      (∃ more : WordProgram, more.length ≤ 1 ∧ (r.rotItemFace ops fi it).program = r.program ++ more) ∧
      ∃ new : List ENode, (r.rotItemFace ops fi it).exprs = r.exprs ++ new := by
  -- a rotation of `r₀` across a node `p₀` below its program
  have rot : ∀ (r₀ : Record) (p₀ k : ℕ), p₀ < r₀.program.length →
      (∀ e ∈ r₀.exprs, e.NodesBelow r₀.program.length) →
      (r₀.rotFace ops fi p₀ k).program = r₀.program ∧
        (∀ e ∈ (r₀.rotFace ops fi p₀ k).exprs, e.NodesBelow r₀.program.length) ∧
        ∃ new, (r₀.rotFace ops fi p₀ k).exprs = r₀.exprs ++ new := by
    intro r₀ p₀ k hp₀ hb₀
    unfold Record.rotFace
    split
    · exact ⟨rfl, hb₀, [], by simp⟩
    · next fm _ =>
      refine ⟨Record.pushExprs_program r₀ _, fun e he => ?_, _, Record.pushExprs_exprs r₀ _⟩
      simp only [Record.setForm_exprs, Record.setContent_exprs, Record.pushExprs_exprs, List.mem_append] at he
      rcases he with he | he
      · exact hb₀ e he
      · exact rotateNodes_below ops r₀ fm hp₀ e he
  rcases it with ⟨p, b⟩ | a
  · have hp : p < r.program.length := hin
    cases b with
    | true =>
      obtain ⟨h₁, h₂, new, h₃⟩ := rot r p _ hp hbelow
      simp only [Record.rotItemFace]
      rw [h₁]
      exact ⟨hB, h₂, hon, ⟨[], by simp, by simp⟩, new, h₃⟩
    | false =>
      set r₀ := r.pushWord (.dual p) with hr₀
      have hl₀ : r₀.program.length = r.program.length + 1 := by simp [hr₀]
      obtain ⟨h₁, h₂, new, h₃⟩ := rot r₀ r.program.length _ (by omega)
        (fun e he => ENode.nodesBelow_mono (by omega) e (hbelow e he))
      simp only [Record.rotItemFace]
      rw [h₁]
      refine ⟨backward_snoc_dual hB hp, h₂, fun q hq => ?_, ⟨[.dual p], by simp, rfl⟩, new, h₃⟩
      rw [hl₀] at hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · rw [hr₀, Record.pushWord_program, WordProgram.word_append _ _ hq]; exact hon q hq
      · rw [hr₀, Record.pushWord_program, word_snoc]; exact MapClosure.onWord_dual (hon p hp)
  · set r₀ := r.pushWord (.letter a.1 (!a.2)) with hr₀
    have hl₀ : r₀.program.length = r.program.length + 1 := by simp [hr₀]
    obtain ⟨h₁, h₂, new, h₃⟩ := rot r₀ r.program.length _ (by omega)
      (fun e he => ENode.nodesBelow_mono (by omega) e (hbelow e he))
    simp only [Record.rotItemFace]
    rw [h₁]
    refine ⟨backward_snoc hB (fun _ _ h => by cases h) (fun _ h => by cases h), h₂, fun q hq => ?_,
      ⟨[.letter a.1 (!a.2)], by simp, rfl⟩, new, h₃⟩
    rw [hl₀] at hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · rw [hr₀, Record.pushWord_program, WordProgram.word_append _ _ hq]; exact hon q hq
    · rw [hr₀, Record.pushWord_program, word_snoc]
      intro x hx
      simp only [WordNode.read, List.mem_singleton] at hx
      subst hx
      exact hwire a rfl

/-! ## Several rotations -/

/-- Rotating a list by `k` and then by `m`, of length `L` with `k + m ≤ L`, rotates it by the two at once, read as
in `NVal.rotateOut`. -/
theorem rotate_drop_take {α : Type} (o : List α) {L a b : ℕ} (ho : o.length = L) (hab : a + b ≤ L) :
    let o' := o.drop (L - a) ++ o.take (L - a)
    o'.drop (L - b) ++ o'.take (L - b) = o.drop (L - (b + a)) ++ o.take (L - (b + a)) := by
  intro o'
  have hl' : o'.length = L := by simp [o', ho]
  have e₁ : o' = o.rotate (L - a) := by rw [List.rotate_eq_drop_append_take (by omega)]
  rw [← List.rotate_eq_drop_append_take (by omega), ← List.rotate_eq_drop_append_take (by omega), e₁,
    List.rotate_rotate]
  by_cases hL : L = 0
  · subst hL
    have : o = [] := List.length_eq_zero_iff.mp ho
    subst this; simp
  rw [← List.rotate_mod, ho, ← List.rotate_mod o (L - (b + a)), ho]
  congr 1
  have : L - a + (L - b) = (L - (b + a)) + L := by omega
  rw [this, Nat.add_mod_right]

/-- **Two rotations of a value are one**, at every output of the length of its target. -/
theorem NVal.rotateOut_rotateOut (x : NVal) {a b : ℕ} (hab : b + a ≤ x.tgt.length) :
    (NVal.rotateOut a (NVal.rotateOut b x)).tgt = (NVal.rotateOut (b + a) x).tgt ∧
      ∀ o i, o.length = x.tgt.length →
        (NVal.rotateOut a (NVal.rotateOut b x)).f o i = (NVal.rotateOut (b + a) x).f o i := by
  have hb : b ≤ x.tgt.length := by omega
  have hl : (x.tgt.drop b ++ x.tgt.take b).length = x.tgt.length := by simp; omega
  refine ⟨?_, fun o i ho => ?_⟩
  · simp only [NVal.rotateOut]
    rw [List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega),
      List.drop_drop, List.take_add, List.append_assoc]
  · simp only [NVal.rotateOut]
    rw [hl]
    congr 1
    exact rotate_drop_take o ho (by omega)

/-- **The invariants of a face whose content is rotated**: the program refers backwards, the expressions refer to it,
it writes words of the listed letters; the content of the face has the sound form `fm` with bank wires, found for it;
every form is of an earlier node; the map of the form has the target of the node. -/
structure FaceRot (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (bank : Bool → ℕ → Prop) (r : Record) (fi : ℕ)
    (fm : BVForm) : Prop where
  backward : Backward r.program
  below : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  on : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)
  face : fi < r.faces.length
  form : r.formOfNode (r.contentOf fi) = some fm
  mem : fm ∈ r.forms
  nodes : ∀ h ∈ r.forms, h.node < r.exprs.length
  sound : r.FormSoundAt K Kt fm
  right : OptBank bank true fm.right
  left : OptBank bank false fm.left
  mapTgt : (nodeValue K r fm.map).tgt = (nodeValue K r fm.node).tgt

/-- The wires of a form after rotations by the items `its`, each carried across the dual of the string of its item. -/
def rotWires (ops : KitFormOps K Kt letters bank Gen) (ws : WordProgram) (s : Bool) : List Item → Option ℕ → Option ℕ
  | [], o => o
  | it :: its, o => rotWires ops ws s its (o.map (ops.rotWire s (WordNode.dualWord (it.word ws))))

/-- **The map of the rotated form has the target of the rotated content.** -/
theorem Record.rotItemFace_mapTgt (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) {r : Record}
    (hB : Backward r.program) (hbelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length)
    (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)) {fi : ℕ}
    (hfi : fi < r.faces.length) {fm : BVForm} (hfo : r.formOfNode (r.contentOf fi) = some fm)
    (hfm : fm ∈ r.forms) (hnodes : ∀ h ∈ r.forms, h.node < r.exprs.length) (hf : r.FormSoundAt K Kt fm)
    (hR : OptBank bank true fm.right) (hL : OptBank bank false fm.left) {it : Item}
    (hin : it.InProgram r.program) (hwire : ∀ a, it = .wire a → a.1 ∈ letters) {R : Word}
    (hv : (nodeValue K r fm.node).tgt = it.word r.program ++ R)
    (hJ : (nodeValue K r fm.map).tgt = it.word r.program ++ R) :
    (nodeValue K (r.rotItemFace ops fi it) (r.exprs.length + 3)).tgt =
      (nodeValue K (r.rotItemFace ops fi it) (r.exprs.length + 4)).tgt := by
  obtain ⟨-, -, -, h₄, -⟩ := Record.rotItemFace_spec hK hdim PL ops M hB hbelow hon hfi hfo hfm hnodes hf hR hL hin
    hwire hv hJ
  rw [h₄]
  have hrot : (NVal.rotateOut (it.word r.program).length (nodeValue K r (r.contentOf fi))).tgt = R ++ it.word r.program := by
    have hnode : fm.node = r.contentOf fi := by have := List.find?_some hfo; simpa using this
    simp only [NVal.rotateOut]; rw [← hnode, hv, List.drop_left, List.take_left]
  rw [hrot]
  -- the map node, in the record before the faces and forms are set
  have key : ∀ (r₀ : Record) (p₀ k : ℕ), k = (it.word r.program).length →
      r₀.program.word p₀ = WordNode.dualWord (it.word r.program) →
      MagicBlocks.OnWord letters (r₀.program.word p₀) → r₀.formOfNode (r₀.contentOf fi) = some fm →
      r₀.exprs.length = r.exprs.length → (nodeValue K r₀ fm.map).tgt = it.word r.program ++ R →
      (nodeValue K (r₀.rotFace ops fi p₀ k) (r.exprs.length + 3)).tgt = R ++ it.word r.program := by
    intro r₀ p₀ k hkk hw₀ hq₀ hfo₀ hl₀ hJ₀
    subst hkk
    have hm₀ : fm.map < r₀.exprs.length := by rw [hl₀]; exact hf.2.1
    have hk : (it.word r.program).length = (r₀.program.word p₀).length := by rw [hw₀, length_dualWord']
    unfold Record.rotFace
    rw [hfo₀]
    simp only
    rw [nodeValue_eq_of K (r' := ((r₀.pushExprs _).setContent fi _).setForm _ _) (r := r₀.pushExprs
      (rotateNodes ops r₀ fm p₀ (it.word r.program).length)) rfl rfl, hk, ← hl₀,
      rotateNodes_map_tgt ops M hm₀ hR hq₀, hJ₀, ← hk, List.drop_left, hw₀, dualWord_dualWord]
  rcases it with ⟨p, b⟩ | a
  · have hp : p < r.program.length := hin
    cases b with
    | true =>
      simp only [Record.rotItemFace]
      exact key r p _ (length_dualWord' _).symm
        (by show _ = WordNode.dualWord (WordNode.dualWord _); rw [dualWord_dualWord]) (hon p hp) hfo rfl hJ
    | false =>
      have hv₀ := nodeValue_pushWord hK hB hbelow (.dual p)
      simp only [Record.rotItemFace]
      exact key (r.pushWord (.dual p)) r.program.length _ rfl (by rw [Record.pushWord_program, word_snoc]; rfl)
        (by rw [Record.pushWord_program, word_snoc]; exact MapClosure.onWord_dual (hon p hp)) hfo rfl
        (by rw [hv₀]; exact hJ)
  · have hv₀ := nodeValue_pushWord hK hB hbelow (.letter a.1 (!a.2))
    simp only [Record.rotItemFace]
    exact key (r.pushWord (.letter a.1 (!a.2))) r.program.length _ rfl
      (by rw [Record.pushWord_program, word_snoc]; rfl)
      (by
        rw [Record.pushWord_program, word_snoc]
        intro x hx
        simp only [WordNode.read, List.mem_singleton] at hx
        subst hx
        exact hwire a rfl) hfo rfl (by rw [hv₀]; exact hJ)

/-- The dual of the string of an item of the program, or of a listed letter, has listed letters. -/
theorem onWord_item_dual {ws : WordProgram} (hon : ∀ p < ws.length, MagicBlocks.OnWord letters (ws.word p))
    {it : Item} (hin : it.InProgram ws) (hw : ∀ a, it = .wire a → a.1 ∈ letters) :
    MagicBlocks.OnWord letters (WordNode.dualWord (it.word ws)) := by
  refine MapClosure.onWord_dual ?_
  rcases it with ⟨p, b⟩ | a
  · cases b
    · exact hon p hin
    · exact MapClosure.onWord_dual (hon p hin)
  · intro x hx
    simp only [Item.word, List.mem_singleton] at hx
    rw [hx]
    exact hw a rfl

/-- **The content of a face rotated by the items `its`**, with its form (proof of Lemma 14.23, `Boxes`): the new
content has a sound form found for it, with the wires carried across the duals of the strings of the items
(`rotWires`); its value is the old content rotated by the letters of the items, at every output of the length of its
target; the earlier nodes keep their values; five expression nodes and at most one program node are written for each
item; only the content of the face changes among the faces. -/
theorem Record.rotItems_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (M : MapClosure K.A.dim letters Gen) (fi : ℕ) :
    ∀ (its : List Item) (r : Record) (fm : BVForm), FaceRot K Kt letters bank r fi fm →
      (∀ it ∈ its, it.InProgram r.program) → (∀ it ∈ its, ∀ a, it = .wire a → a.1 ∈ letters) →
      (∃ R, (nodeValue K r fm.node).tgt = itemsWord r.program its ++ R) →
      ∃ fm', FaceRot K Kt letters bank (r.rotItems ops fi its) fi fm' ∧
        fm'.node = (r.rotItems ops fi its).contentOf fi ∧
        (nodeValue K (r.rotItems ops fi its) fm'.node).tgt =
          (NVal.rotateOut (itemsWord r.program its).length (nodeValue K r fm.node)).tgt ∧
        (∀ o i, o.length = (nodeValue K r fm.node).tgt.length →
          (nodeValue K (r.rotItems ops fi its) fm'.node).f o i =
            (NVal.rotateOut (itemsWord r.program its).length (nodeValue K r fm.node)).f o i) ∧
        fm'.right = rotWires ops r.program true its fm.right ∧ fm'.left = rotWires ops r.program false its fm.left ∧
        (∀ i < r.exprs.length, nodeValue K (r.rotItems ops fi its) i = nodeValue K r i) ∧
        (∃ new : List ENode, new.length = 5 * its.length ∧ (r.rotItems ops fi its).exprs = r.exprs ++ new) ∧
        (∃ more : WordProgram, more.length ≤ its.length ∧ (r.rotItems ops fi its).program = r.program ++ more) ∧
        (r.rotItems ops fi its).faces = r.faces.modify fi (fun f => (f.1, f.2.1, fm'.node)) ∧
        (∀ h ∈ r.forms, h.node ≠ fm.node → h ∈ (r.rotItems ops fi its).forms) ∧
        ((∀ s b, bank s b → (K.wire b).1 ∈ letters) → Gen (nodeValue K r fm.map) →
          Gen (nodeValue K (r.rotItems ops fi its) fm'.map)) ∧
        (fm'.node = fm.node ∨ r.exprs.length ≤ fm'.node)
  | [], r, fm, hr, _, _, _ => by
    have hnode : fm.node = r.contentOf fi := by have := List.find?_some hr.form; simpa using this
    refine ⟨fm, hr, hnode, ?_, fun o i ho => ?_, rfl, rfl, fun _ _ => rfl, ⟨[], rfl, by simp [Record.rotItems]⟩,
      ⟨[], by simp, by simp [Record.rotItems]⟩, ?_, fun h hh _ => hh, fun _ g => g, Or.inl rfl⟩
    · simp [Record.rotItems, NVal.rotateOut, itemsWord]
    · simp only [Record.rotItems, NVal.rotateOut, itemsWord, List.flatMap_nil, List.length_nil, Nat.sub_zero]
      rw [← ho, List.drop_length, List.take_length, List.nil_append]
    · show r.faces = _
      apply List.ext_getElem (by simp)
      intro j h₁ h₂
      rw [List.getElem_modify]
      split
      · next e =>
        subst e
        have hc : fm.node = (r.faces[fi]'h₁).2.2 := by
          rw [hnode]; simp only [Record.contentOf]; rw [List.getD_eq_getElem]
        exact Prod.ext rfl (Prod.ext rfl hc.symm)
      · rfl
  | it :: its, r, fm, hr, hin, hwire, ⟨R, hv⟩ => by
    have hin₀ : it.InProgram r.program := hin it List.mem_cons_self
    have hw₀ : ∀ a, it = .wire a → a.1 ∈ letters := hwire it List.mem_cons_self
    have hv₀ : (nodeValue K r fm.node).tgt = it.word r.program ++ (itemsWord r.program its ++ R) := by
      rw [hv]; simp [itemsWord, List.append_assoc]
    have hJ₀ : (nodeValue K r fm.map).tgt = it.word r.program ++ (itemsWord r.program its ++ R) := by
      rw [hr.mapTgt, hv₀]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, ⟨more, hmore, h₇⟩, h₈, h₉, h₁₀⟩ :=
      Record.rotItemFace_spec hK hdim PL ops M hr.backward hr.below hr.on hr.face hr.form hr.mem hr.nodes hr.sound
        hr.right hr.left hin₀ hw₀ hv₀ hJ₀
    have hmt := Record.rotItemFace_mapTgt hK hdim PL ops M hr.backward hr.below hr.on hr.face hr.form hr.mem hr.nodes
      hr.sound hr.right hr.left hin₀ hw₀ hv₀ hJ₀
    obtain ⟨pB, pE, pO, -, new₁, hnew₁⟩ := Record.rotItemFace_prog ops hr.backward hr.below hr.on fi hin₀ hw₀
    set r₁ := r.rotItemFace ops fi it with hr₁
    set g := rotItemForm ops r.exprs.length fm (it.word r.program) with hg
    have hnode : fm.node = r.contentOf fi := by have := List.find?_some hr.form; simpa using this
    have hgm : g ∈ r₁.forms := by
      rw [h₈]; exact List.mem_map.mpr ⟨fm, hr.mem, by simp⟩
    have hr₁' : FaceRot K Kt letters bank r₁ fi g := by
      refine ⟨pB, pE, pO, by rw [h₉, List.length_modify]; exact hr.face, by rw [h₁]; exact h₂, hgm, ?_, h₃,
        optBank_rotWire ops (onWord_item_dual hr.on hin₀ hw₀) hr.right,
        optBank_rotWire ops (onWord_item_dual hr.on hin₀ hw₀) hr.left, hmt⟩
      intro h hh
      rw [h₈] at hh
      obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
      have := hr.nodes h' hh'
      split <;> simp [hg, rotItemForm] <;> omega
    have hin₁ : ∀ it' ∈ its, it'.InProgram r₁.program := fun it' h' => by
      rw [h₇]; exact (hin it' (List.mem_cons_of_mem _ h')).append more
    have hws : itemsWord r₁.program its = itemsWord r.program its := by
      rw [h₇]; exact itemsWord_append_prog _ _ _ fun it' h' => hin it' (List.mem_cons_of_mem _ h')
    have hv₁ : (nodeValue K r₁ g.node).tgt = itemsWord r₁.program its ++ (R ++ it.word r.program) := by
      show (nodeValue K r₁ (r.exprs.length + 4)).tgt = _
      rw [h₄, ← hnode]
      simp only [NVal.rotateOut]
      rw [hv₀, List.drop_left, List.take_left, hws, List.append_assoc]
    obtain ⟨fm', hr', hnode', ht', hf', hright, hleft, hearly, ⟨new', hlen', hex'⟩, ⟨more', hmore', hprog'⟩, hfaces',
      hforms', hgen', hnew'⟩ := Record.rotItems_spec hK hdim PL ops M fi its r₁ g hr₁' hin₁
        (fun it' h' => hwire it' (List.mem_cons_of_mem _ h')) ⟨R ++ it.word r.program, hv₁⟩
    have hrw : r.rotItems ops fi (it :: its) = r₁.rotItems ops fi its := rfl
    have hv₁' : nodeValue K r₁ g.node = NVal.rotateOut (it.word r.program).length (nodeValue K r fm.node) := by
      show nodeValue K r₁ (r.exprs.length + 4) = _
      rw [h₄, hnode]
    have hlen : (it.word r.program).length + (itemsWord r.program its).length ≤ (nodeValue K r fm.node).tgt.length := by
      rw [hv₀]; simp
    have hiw : (itemsWord r.program (it :: its)).length = (it.word r.program).length + (itemsWord r.program its).length := by
      simp [itemsWord]
    obtain ⟨cT, cF⟩ := NVal.rotateOut_rotateOut (nodeValue K r fm.node) hlen
    have hwires : ∀ (s : Bool) (o : Option ℕ), rotWires ops r₁.program s its o = rotWires ops r.program s its o := by
      intro s₀
      have key : ∀ (l : List Item), (∀ it' ∈ l, it'.InProgram r.program) → ∀ o,
          rotWires ops r₁.program s₀ l o = rotWires ops r.program s₀ l o := by
        intro l
        induction l with
        | nil => intro _ o; rfl
        | cons a l ih =>
          intro hl o
          simp only [rotWires]
          rw [h₇, Item.word_append _ _ a (hl a List.mem_cons_self)]
          rw [← h₇]
          exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _
      exact key its fun it' h' => hin it' (List.mem_cons_of_mem _ h')
    rw [hrw]
    refine ⟨fm', hr', hnode', ?_, fun o i ho => ?_, ?_, ?_, fun i hi => ?_, ⟨new₁ ++ new', ?_, ?_⟩,
      ⟨more ++ more', by simp; omega, by rw [hprog', h₇, List.append_assoc]⟩, ?_, fun h hh hne => ?_, fun hb gm => ?_,
      Or.inr ?_⟩
    · rw [ht', hv₁', hws, hiw]; exact cT
    · have ho₁ : o.length = (nodeValue K r₁ g.node).tgt.length := by
        rw [hv₁']; simp only [NVal.rotateOut]; simp; omega
      rw [hf' o i ho₁, hv₁', hws, hiw]; exact cF o i ho
    · rw [hright, hwires]; rfl
    · rw [hleft, hwires]; rfl
    · rw [hearly i (by rw [h₆]; omega), h₅ i hi]
    · have : new₁.length = 5 := by
        have := congrArg List.length hnew₁; simp at this; omega
      simp [this, hlen']; ring
    · rw [hex', hnew₁, List.append_assoc]
    · rw [hfaces', h₉]
      apply List.ext_getElem (by simp)
      intro j h₁' h₂'
      simp only [List.getElem_modify]
      split <;> rfl
    · have hmem : h ∈ r₁.forms := by rw [h₈]; exact List.mem_map.mpr ⟨h, hh, by simp [hne]⟩
      refine hforms' h hmem ?_
      show h.node ≠ r.exprs.length + 4
      have := hr.nodes h hh; omega
    · exact hgen' hb (h₁₀ hb gm)
    · rcases hnew' with h | h
      · rw [h]; show r.exprs.length ≤ r.exprs.length + 4; omega
      · rw [h₆] at h; omega

end SymPlGH.Paper.Section14Record
