module

public import SymPlGH.Paper.Section14RecordMoveClearVertexContent
public import SymPlGH.Paper.Section14RecordMoveM2InvCup
public import SymPlGH.Paper.Section14RecordMoveM2InvRunTyped
public import SymPlGH.Paper.Section14RecordFormsNodes
public import SymPlGH.Paper.Section14RecordEntranceFormsSound
public import SymPlGH.Paper.Section14RecordExprsRefs

/-!
# One cup placed in the content of a face, with its form (proof of Lemma 14.23, `Boxes`)

The clearing of a vertex places cups in the contents of the faces one at a time (`placeOneCup`): the cup of the
string of a node `p` of the program is placed at a letter both in the map of the form of the content and in the
content, and the form of the content becomes the new form. On a record this is `Record.cupStep`. When the target items
of the content are cut at the letter of the cup at an item boundary (`CupFits`), the step keeps the invariants of the
expressions and the forms (`CupInv`): the nodes refer backwards and to the program, each at most once as an argument
and as a map, the contents are free, the maps of the forms are free, the forms are distinct, typed, sound, generated
and in the banks, the composites typecheck, and the nodes below the contents and the maps are visited once each
(`CupInv.cupStep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## The step -/

/-- The content of the face at the place `fi` of the list of faces. -/
def Record.cvFaceContent (r : Record) (fi : ℕ) : ℕ := (r.faces.getD fi ([], [], 0)).2.2

/-- **One cup placed** in the content of the face at the place `fi`, and in the map of its form (`placeOneCup`). -/
def Record.cupStep (r : Record) (fi : ℕ) (c : ℕ × ℕ) : Record :=
  { r with
    exprs := (placeOneCup (r.exprs, r.forms, r.cvFaceContent fi) c).1
    forms := (placeOneCup (r.exprs, r.forms, r.cvFaceContent fi) c).2.1
    faces := r.faces.modify fi fun f => (f.1, f.2.1, (placeOneCup (r.exprs, r.forms, r.cvFaceContent fi) c).2.2) }

/-! ## Nodes below a node -/

theorem cvBelow_stable (R : Record) (hB : R.ExprsBackward) : ∀ (j f₁ f₂ : ℕ), j < f₁ → j < f₂ →
    R.below f₁ j = R.below f₂ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro f₁ f₂ h₁ h₂
    obtain ⟨g₁, rfl⟩ : ∃ g, f₁ = g + 1 := ⟨f₁ - 1, by omega⟩
    obtain ⟨g₂, rfl⟩ : ∃ g, f₂ = g + 1 := ⟨f₂ - 1, by omega⟩
    rw [Record.below.eq_2, Record.below.eq_2]
    congr 1
    refine List.flatMap_congr fun c hc => ?_
    by_cases hj : j < R.exprs.length
    · rw [List.getD_eq_getElem _ _ hj] at hc
      exact ih c (hB j hj c hc) g₁ g₂ (by have := hB j hj c hc; omega) (by have := hB j hj c hc; omega)
    · rw [List.getD_eq_default _ _ (by omega)] at hc
      simp [ENode.refs] at hc

theorem cvBelow_extend_eq {r r' : Record} {new : List ENode} (hn : r'.exprs = r.exprs ++ new)
    (hB : r.ExprsBackward) : ∀ (f j : ℕ), j < r.exprs.length → r'.below f j = r.below f j
  | 0, _, _ => rfl
  | f + 1, j, hj => by
    rw [Record.below.eq_2, Record.below.eq_2]
    have e : r'.exprs.getD j (.cup 0) = r.exprs.getD j (.cup 0) := by
      rw [hn, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hj,
        List.getD_eq_getElem _ _ hj]
    rw [e]
    congr 1
    refine List.flatMap_congr fun c hc => ?_
    rw [List.getD_eq_getElem _ _ hj] at hc
    exact cvBelow_extend_eq hn hB f c (lt_trans (hB j hj c hc) hj)

theorem cvBelow_lt (R : Record) (hB : R.ExprsBackward) : ∀ (f j : ℕ), j < R.exprs.length → ∀ x ∈ R.below f j,
    x < R.exprs.length
  | 0, _, _, x, hx => by simp [Record.below] at hx
  | f + 1, j, hj, x, hx => by
    rw [Record.below.eq_2, List.mem_cons, List.mem_flatMap] at hx
    rcases hx with rfl | ⟨c, hc, hx⟩
    · exact hj
    · rw [List.getD_eq_getElem _ _ hj] at hc
      exact cvBelow_lt R hB f c (lt_trans (hB j hj c hc) hj) x hx

/-! ## The invariants of the expressions -/

/-- **The invariants of the expressions and the forms** that the placing of cups keeps. -/
structure CupInv (K : RecordKit) (Kt : OpenKit) (r : Record) : Prop where
  backward : Backward r.program
  exprsBelow : ∀ e ∈ r.exprs, e.NodesBelow r.program.length
  exprLinear : r.ExprsLinear
  exprBackward : r.ExprsBackward
  contentsFree : r.ContentsFree
  mapsFree : ∀ fm ∈ r.forms, fm.map ∉ r.exprs.flatMap ENode.argRefs ∧
    (fm.map ∈ r.exprs.flatMap ENode.mapRefs → ∃ b, r.exprs[fm.node]? = some (.apply fm.map b)) ∧
    ∀ f ∈ r.faces, fm.map ≠ f.2.2
  formsNodup : (r.forms.map BVForm.node).Nodup ∧ (r.forms.map BVForm.map).Nodup
  formItems : ∀ fm ∈ r.forms, ∃ src tgt, r.exprLegs K fm.node = some ([], tgt) ∧
    r.exprLegs K fm.map = some (src, tgt)
  formsInBanks : ∀ fm ∈ r.forms, (∀ N, fm.right = some N → K.bank true (K.wire N)) ∧
    ∀ N, fm.left = some N → K.bank false (K.wire N)
  formsGen : ∀ fm ∈ r.forms,
    K.gen (nodeValue K r fm.map).src (nodeValue K r fm.map).tgt (nodeValue K r fm.map).f
  exprTyped : r.ExprTyped K
  fixedArity : ∀ e ∈ r.exprs, match e with
    | .fixed _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord r.program s).length + (legWord r.program g).length ≤ K.arity
    | _ => True
  typed : r.WellTyped K
  belowSep : r.BelowSep
  sound : r.FormsSound K Kt

/-- **The cup fits the content of the face at `fi`**: its node is a node of the program, and the target items of the
content are cut at its letter at an item boundary. -/
def CupFits (K : RecordKit) (r : Record) (fi : ℕ) (c : ℕ × ℕ) : Prop :=
  c.2 < r.program.length ∧ ∃ tgt s, r.exprLegs K (r.cvFaceContent fi) = some ([], tgt) ∧
    splitItems r.program c.1 tgt = some s

/-! ## The step, unfolded -/

section Step

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {fi : ℕ} {c : ℕ × ℕ}

theorem CupInv.content_form (hI : CupInv K Kt r) (hfi : fi < r.faces.length) :
    ∃ fm ∈ r.forms, fm.node = r.cvFaceContent fi ∧
      r.forms.find? (fun g => g.node == r.cvFaceContent fi) = some fm := by
  have hmem : r.faces[fi] ∈ r.faces := List.getElem_mem hfi
  have hc : r.cvFaceContent fi = r.faces[fi].2.2 := by simp [Record.cvFaceContent, List.getElem?_eq_getElem hfi]
  obtain ⟨fm, hfm, hn⟩ := hI.sound.2 _ hmem
  cases hfd : r.forms.find? (fun g => g.node == r.cvFaceContent fi) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hfd fm hfm
    simp [hn, hc] at this
  | some g =>
    have hg := List.mem_of_find?_eq_some hfd
    have hgn := List.find?_some hfd
    simp only [beq_iff_eq] at hgn
    exact ⟨g, hg, hgn, rfl⟩

/-- The new form of the content after the cup. -/
def cupForm (r : Record) (fm : BVForm) : BVForm := ⟨r.exprs.length + 1, fm.right, fm.left, r.exprs.length⟩

theorem cupStep_eq {fm : BVForm} (hfd : r.forms.find? (fun g => g.node == r.cvFaceContent fi) = some fm) :
    r.cupStep fi c =
      { ((r.pushExpr (.placeCup c.2 fm.map c.1)).pushExpr (.placeCup c.2 (r.cvFaceContent fi) c.1)) with
        forms := r.forms.map fun g => if g.node = r.cvFaceContent fi then cupForm r fm else g
        faces := r.faces.modify fi fun f => (f.1, f.2.1, r.exprs.length + 1) } := by
  simp only [Record.cupStep, placeOneCup, hfd, Record.pushExpr, cupForm, List.append_assoc, List.cons_append,
    List.nil_append]

end Step

/-! ## Lists -/

theorem cv_mem_set_nodup {L : List ℕ} (hL : L.Nodup) {i : ℕ} (hi : i < L.length) {x a : ℕ} (hx : x ∈ L.set i a) :
    x = a ∨ (x ∈ L ∧ x ≠ L[i]) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_set]
  by_cases hik : i = k
  · simp [hik]
  · simp only [hik, ite_false]
    refine .inr ⟨List.getElem_mem _, fun he => hik ?_⟩
    exact ((List.Nodup.getElem_inj_iff hL).mp he).symm

theorem cv_contents_modify (l : List (List ℕ × List (List RItem) × ℕ)) (fi n : ℕ) :
    (l.modify fi fun f => (f.1, f.2.1, n)).map (fun f => f.2.2) = (l.map fun f => f.2.2).set fi n := by
  refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_modify, List.getElem_set]
  split <;> simp_all

theorem cv_mem_refs_lt {r : Record} (hB : r.ExprsBackward) {j : ℕ} (h : j ∈ r.exprs.flatMap ENode.refs) :
    j < r.exprs.length := by
  obtain ⟨e, he, hj⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  exact lt_trans (hB i hi j hj) hi

theorem cv_nodup_flatMap_set {L : List ℕ} {B B' : ℕ → List ℕ} {j a : ℕ} (hj : j < L.length) (hL : L.Nodup)
    (h : (L.flatMap B).Nodup) (hold : ∀ u ∈ L, u ≠ L[j] → B' u = B u) (hnew : B' a = a :: B L[j])
    (ha : a ∉ L.flatMap B) : ((L.set j a).flatMap B').Nodup := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left_iff.mpr (fun h => absurd hj h)]
  have hsplit : L = L.take j ++ L[j] :: L.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hnd : (L[j] :: (L.take j ++ L.drop (j + 1))).Nodup := by
    have := hL; rw [hsplit] at this; exact List.nodup_middle.mp this
  have hni := (List.nodup_cons.mp hnd).1
  have hA : ∀ u ∈ L.take j, B' u = B u := fun u hu =>
    hold u (List.mem_of_mem_take hu) fun e => hni (List.mem_append_left _ (e ▸ hu))
  have hZ : ∀ u ∈ L.drop (j + 1), B' u = B u := fun u hu =>
    hold u (List.mem_of_mem_drop hu) fun e => hni (List.mem_append_right _ (e ▸ hu))
  have e₁ : (L.take j ++ a :: L.drop (j + 1)).flatMap B' =
      (L.take j).flatMap B ++ a :: (B L[j] ++ (L.drop (j + 1)).flatMap B) := by
    rw [List.flatMap_append, List.flatMap_cons, hnew, List.flatMap_congr hA, List.flatMap_congr hZ]
    simp
  have e₂ : L.flatMap B = (L.take j).flatMap B ++ (B L[j] ++ (L.drop (j + 1)).flatMap B) := by
    have e : L.flatMap B = (L.take j ++ L[j] :: L.drop (j + 1)).flatMap B := by rw [← hsplit]
    rw [e, List.flatMap_append, List.flatMap_cons]
  rw [e₁]
  refine List.nodup_middle.mpr (List.nodup_cons.mpr ⟨?_, ?_⟩)
  · rw [← e₂]; exact ha
  · rw [← e₂]; exact h

/-! ## The invariants after one cup -/

/-- The record after one cup, written out with the form `fm` of the content. -/
def Record.cupRec (r : Record) (fi : ℕ) (c : ℕ × ℕ) (fm : BVForm) : Record :=
  { ((r.pushExpr (.placeCup c.2 fm.map c.1)).pushExpr (.placeCup c.2 (r.cvFaceContent fi) c.1)) with
    forms := r.forms.map fun g => if g.node = r.cvFaceContent fi then cupForm r fm else g
    faces := r.faces.modify fi fun f => (f.1, f.2.1, r.exprs.length + 1) }

theorem cupStep_eq_cupRec {r : Record} {fi : ℕ} {c : ℕ × ℕ} {fm : BVForm}
    (hfd : r.forms.find? (fun g => g.node == r.cvFaceContent fi) = some fm) : r.cupStep fi c = r.cupRec fi c fm :=
  cupStep_eq hfd

section StepInv

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {fi : ℕ} {c : ℕ × ℕ} {fm : BVForm}

theorem CupInv.content_lt (hI : CupInv K Kt r) : ∀ f ∈ r.faces, f.2.2 < r.exprs.length := by
  intro f hf
  obtain ⟨g, hg, hn⟩ := hI.sound.2 f hf
  exact hn ▸ (hI.sound.1 g hg).1

theorem CupInv.form_lt (hI : CupInv K Kt r) : ∀ g ∈ r.forms, g.node < r.exprs.length ∧ g.map < r.exprs.length :=
  fun g hg => ⟨(hI.sound.1 g hg).1, (hI.sound.1 g hg).2.1⟩

theorem cupRec_exprs : (r.cupRec fi c fm).exprs =
    r.exprs ++ [.placeCup c.2 fm.map c.1, .placeCup c.2 (r.cvFaceContent fi) c.1] := by
  simp [Record.cupRec, Record.pushExpr]

@[simp] theorem cupRec_program : (r.cupRec fi c fm).program = r.program := rfl

theorem cupRec_extends : r.Extends (r.cupRec fi c fm) := ⟨⟨[], by simp⟩, ⟨_, cupRec_exprs⟩⟩

theorem cupRec_length : (r.cupRec fi c fm).exprs.length = r.exprs.length + 2 := by
  simp [cupRec_exprs]

theorem cupRec_contents : (r.cupRec fi c fm).faces.map (fun f => f.2.2) =
    (r.faces.map fun f => f.2.2).set fi (r.exprs.length + 1) := cv_contents_modify _ _ _

theorem cupRec_nodeValue_lt (K : RecordKit) {i : ℕ} (hi : i < r.exprs.length) :
    nodeValue K (r.cupRec fi c fm) i = nodeValue K r i := by
  show nodeValue K ((r.pushExpr _).pushExpr _) i = _
  rw [nodeValue_pushExpr_lt K _ _ (by simp; omega), nodeValue_pushExpr_lt K _ _ hi]

theorem cupRec_exprLegs_lt (K : RecordKit) {i : ℕ} (hi : i < r.exprs.length) :
    (r.cupRec fi c fm).exprLegs K i = r.exprLegs K i := by
  show ((r.pushExpr _).pushExpr _).exprLegs K i = _
  rw [exprLegs_pushExpr_lt K _ _ (by simp; omega), exprLegs_pushExpr_lt K _ _ hi]

theorem cupRec_getElem_first (h : r.exprs.length < (r.cupRec fi c fm).exprs.length) :
    (r.cupRec fi c fm).exprs[r.exprs.length] = .placeCup c.2 fm.map c.1 := by
  simp [cupRec_exprs]

theorem cupRec_getElem_second (h : r.exprs.length + 1 < (r.cupRec fi c fm).exprs.length) :
    (r.cupRec fi c fm).exprs[r.exprs.length + 1] = .placeCup c.2 (r.cvFaceContent fi) c.1 := by
  simp [cupRec_exprs]

variable (hI : CupInv K Kt r) (hfi : fi < r.faces.length) (hfm : fm ∈ r.forms) (hfn : fm.node = r.cvFaceContent fi)

include hI hfi in
theorem CupInv.faceContent_lt : r.cvFaceContent fi < r.exprs.length := by
  have : r.cvFaceContent fi = r.faces[fi].2.2 := by simp [Record.cvFaceContent, List.getElem?_eq_getElem hfi]
  rw [this]; exact hI.content_lt _ (List.getElem_mem hfi)

include hfi in
theorem faceContent_mem : r.cvFaceContent fi ∈ r.faces.map (fun f => f.2.2) := by
  have : r.cvFaceContent fi = r.faces[fi].2.2 := by simp [Record.cvFaceContent, List.getElem?_eq_getElem hfi]
  rw [this]; exact List.mem_map_of_mem (List.getElem_mem hfi)

include hI hfi in
/-- A content after the cup: the new one, or an old one other than that of the face at `fi`. -/
theorem cupRec_content_cases {x : ℕ} (hx : x ∈ (r.cupRec fi c fm).faces.map (fun f => f.2.2)) :
    x = r.exprs.length + 1 ∨ (x ∈ r.faces.map (fun f => f.2.2) ∧ x ≠ r.cvFaceContent fi) := by
  rw [cupRec_contents] at hx
  have hl : fi < (r.faces.map fun f => f.2.2).length := by simpa using hfi
  rcases cv_mem_set_nodup hI.contentsFree.1 hl hx with h | ⟨h₁, h₂⟩
  · exact .inl h
  · refine .inr ⟨h₁, fun e => h₂ ?_⟩
    rw [e]; simp [Record.cvFaceContent, List.getElem?_eq_getElem hfi]

/-- A form after the cup: the new form of the content, or an old form of another node. -/
theorem cupRec_form_cases {g : BVForm} (hg : g ∈ (r.cupRec fi c fm).forms) :
    g = cupForm r fm ∨ (g ∈ r.forms ∧ g.node ≠ r.cvFaceContent fi) := by
  simp only [Record.cupRec, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  by_cases h : g₀.node = r.cvFaceContent fi
  · exact .inl (by simp [h])
  · exact .inr (by simp [h, hg₀])

include hfm hfn in
theorem cupForm_mem : cupForm r fm ∈ (r.cupRec fi c fm).forms := by
  simp only [Record.cupRec, List.mem_map]
  exact ⟨fm, hfm, by simp [hfn]⟩

theorem old_form_mem {g : BVForm} (hg : g ∈ r.forms) (hn : g.node ≠ r.cvFaceContent fi) :
    g ∈ (r.cupRec fi c fm).forms := by
  simp only [Record.cupRec, List.mem_map]
  exact ⟨g, hg, by simp [hn]⟩

include hI hfm hfn in
theorem form_eq_of_node {g : BVForm} (hg : g ∈ r.forms) (hn : g.node = r.cvFaceContent fi) : g = fm :=
  List.inj_on_of_nodup_map hI.formsNodup.1 hg hfm (hn.trans hfn.symm)

end StepInv

/-! ## The fields after one cup -/

section StepFields

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {fi : ℕ} {c : ℕ × ℕ} {fm : BVForm}
variable (hI : CupInv K Kt r) (hfi : fi < r.faces.length) (hfm : fm ∈ r.forms) (hfn : fm.node = r.cvFaceContent fi)

include hI hfm in
theorem fm_map_lt : fm.map < r.exprs.length := (hI.form_lt fm hfm).2

include hI hfi hfm in
theorem fm_map_ne_content : fm.map ≠ r.cvFaceContent fi := by
  have : r.cvFaceContent fi = r.faces[fi].2.2 := by simp [Record.cvFaceContent, List.getElem?_eq_getElem hfi]
  rw [this]; exact (hI.mapsFree fm hfm).2.2 _ (List.getElem_mem hfi)

theorem cupRec_refs : (r.cupRec fi c fm).exprs.flatMap ENode.refs =
    r.exprs.flatMap ENode.refs ++ [fm.map, r.cvFaceContent fi] := by
  rw [cupRec_exprs]; simp [ENode.refs]

theorem cupRec_argRefs : (r.cupRec fi c fm).exprs.flatMap ENode.argRefs =
    r.exprs.flatMap ENode.argRefs ++ [fm.map, r.cvFaceContent fi] := by
  rw [cupRec_exprs]; simp [ENode.argRefs, ENode.refs]

theorem cupRec_mapRefs : (r.cupRec fi c fm).exprs.flatMap ENode.mapRefs = r.exprs.flatMap ENode.mapRefs := by
  rw [cupRec_exprs]; simp [ENode.mapRefs]

theorem cupRec_new_cases {i : ℕ} (hi : i < (r.cupRec fi c fm).exprs.length) (hold : r.exprs.length ≤ i) :
    i = r.exprs.length ∨ i = r.exprs.length + 1 := by
  rw [cupRec_length] at hi; omega

include hI hfm in
theorem cupRec_nodeValue_first (K : RecordKit) :
    nodeValue K (r.cupRec fi c fm) r.exprs.length =
      NVal.insertOut c.1 (NVal.cupOf (r.program.word c.2)) (nodeValue K r fm.map) := by
  have hm := fm_map_lt hI hfm
  rw [nodeValue_placeCup_at (r := r.cupRec fi c fm) (by rw [cupRec_length]; omega) (cupRec_getElem_first _) hm,
    cupRec_nodeValue_lt K hm]
  rfl

include hI hfi in
theorem cupRec_nodeValue_second (K : RecordKit) :
    nodeValue K (r.cupRec fi c fm) (r.exprs.length + 1) =
      NVal.insertOut c.1 (NVal.cupOf (r.program.word c.2)) (nodeValue K r (r.cvFaceContent fi)) := by
  have hm := hI.faceContent_lt hfi
  rw [nodeValue_placeCup_at (r := r.cupRec fi c fm) (by rw [cupRec_length]; omega) (cupRec_getElem_second _)
    (by omega), cupRec_nodeValue_lt K hm]
  rfl

include hI hfm in
theorem cupRec_exprLegs_first (K : RecordKit) :
    (r.cupRec fi c fm).exprLegs K r.exprs.length = (r.exprLegs K fm.map).bind fun x =>
      (splitItems r.program c.1 x.2).map fun s => (x.1, s.1 ++ [Item.node c.2 false, Item.node c.2 true] ++ s.2) := by
  have hm := fm_map_lt hI hfm
  rw [exprLegs_placeCup_at (r := r.cupRec fi c fm) (by rw [cupRec_length]; omega) (cupRec_getElem_first _) hm,
    cupRec_exprLegs_lt K hm]
  rfl

include hI hfi in
theorem cupRec_exprLegs_second (K : RecordKit) :
    (r.cupRec fi c fm).exprLegs K (r.exprs.length + 1) = (r.exprLegs K (r.cvFaceContent fi)).bind fun x =>
      (splitItems r.program c.1 x.2).map fun s => (x.1, s.1 ++ [Item.node c.2 false, Item.node c.2 true] ++ s.2) := by
  have hm := hI.faceContent_lt hfi
  rw [exprLegs_placeCup_at (r := r.cupRec fi c fm) (by rw [cupRec_length]; omega) (cupRec_getElem_second _)
    (by omega), cupRec_exprLegs_lt K hm]
  rfl

include hI hfi hfm in
theorem cupRec_exprBackward : (r.cupRec fi c fm).ExprsBackward := by
  refine exprsBackward_extend cupRec_extends hI.exprBackward fun i hi hold c' hc => ?_
  have hm := fm_map_lt hI hfm
  have hcl := hI.faceContent_lt hfi
  rcases cupRec_new_cases hi hold with rfl | rfl
  · rw [cupRec_getElem_first] at hc; simp [ENode.refs] at hc; omega
  · rw [cupRec_getElem_second] at hc; simp [ENode.refs] at hc; omega

include hI in
theorem cupRec_exprsBelow (hp : c.2 < r.program.length) :
    ∀ e ∈ (r.cupRec fi c fm).exprs, e.NodesBelow (r.cupRec fi c fm).program.length := by
  intro e he
  rw [cupRec_exprs] at he
  rcases List.mem_append.mp he with he | he
  · exact hI.exprsBelow e he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact hp

include hI hfi hfm in
theorem cupRec_exprLinear : (r.cupRec fi c fm).ExprsLinear := by
  refine exprsLinear_extend cupRec_exprs hI.exprLinear ?_ ?_ (by simp [ENode.mapRefs])
  · simp only [ENode.argRefs, ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append]
    exact List.nodup_cons.mpr ⟨by simpa using fm_map_ne_content hI hfi hfm, List.nodup_singleton _⟩
  · intro x hx
    simp only [ENode.argRefs, ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hI.mapsFree fm hfm).1
    · intro h
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp h
      have hmem := faceContent_mem hfi
      obtain ⟨f, hf, hfc⟩ := List.mem_map.mp hmem
      exact hI.contentsFree.2 f hf (hfc ▸ List.mem_flatMap.mpr ⟨e, he, argRefs_sub_refs e _ hx⟩)

include hI hfi hfm in
theorem cupRec_contentsFree : (r.cupRec fi c fm).ContentsFree := by
  have hm := fm_map_lt hI hfm
  have hcl := hI.faceContent_lt hfi
  refine ⟨?_, fun f hf => ?_⟩
  · rw [cupRec_contents]
    refine List.Nodup.set hI.contentsFree.1 fun h => ?_
    obtain ⟨f, hf, he⟩ := List.mem_map.mp h
    have := hI.content_lt f hf
    omega
  · rw [cupRec_refs]
    rcases cupRec_content_cases hI hfi (c := c) (fm := fm) (List.mem_map_of_mem hf) with h | ⟨h₁, h₂⟩
    · rw [h]
      intro hx
      rcases List.mem_append.mp hx with hx | hx
      · have := cv_mem_refs_lt hI.exprBackward hx; omega
      · simp at hx; omega
    · obtain ⟨f₀, hf₀, he⟩ := List.mem_map.mp h₁
      intro hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hI.contentsFree.2 f₀ hf₀ (he ▸ hx)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx
        · exact (hI.mapsFree fm hfm).2.2 f₀ hf₀ (he.trans hx).symm
        · exact h₂ hx

include hI hfi hfm hfn in
theorem cupRec_mapsFree : ∀ g ∈ (r.cupRec fi c fm).forms, g.map ∉ (r.cupRec fi c fm).exprs.flatMap ENode.argRefs ∧
    (g.map ∈ (r.cupRec fi c fm).exprs.flatMap ENode.mapRefs →
      ∃ b, (r.cupRec fi c fm).exprs[g.node]? = some (.apply g.map b)) ∧
    ∀ f ∈ (r.cupRec fi c fm).faces, g.map ≠ f.2.2 := by
  have hm := fm_map_lt hI hfm
  have hcl := hI.faceContent_lt hfi
  intro g hg
  rw [cupRec_argRefs, cupRec_mapRefs]
  rcases cupRec_form_cases hg with rfl | ⟨hg₀, hgn⟩
  · simp only [cupForm]
    refine ⟨fun h => ?_, fun h => ?_, fun f hf => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · have := cv_mem_refs_lt hI.exprBackward (List.mem_flatMap.mpr (by
          obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp h; exact ⟨e, he, argRefs_sub_refs e _ hx⟩))
        omega
      · simp at h; omega
    · exfalso
      obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp h
      have := cv_mem_refs_lt hI.exprBackward (List.mem_flatMap.mpr ⟨e, he, (ENode.mapRefs_sublist e).subset hx⟩)
      omega
    · rcases cupRec_content_cases hI hfi (c := c) (fm := fm) (List.mem_map_of_mem hf) with h | ⟨h₁, -⟩
      · omega
      · obtain ⟨f₀, hf₀, he⟩ := List.mem_map.mp h₁
        have := hI.content_lt f₀ hf₀; omega
  · have hgm := (hI.form_lt g hg₀).2
    have hgnl := (hI.form_lt g hg₀).1
    have hne : g ≠ fm := fun e => hgn (e ▸ hfn)
    refine ⟨fun h => ?_, fun h => ?_, fun f hf => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact (hI.mapsFree g hg₀).1 h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · exact hne (List.inj_on_of_nodup_map hI.formsNodup.2 hg₀ hfm h)
        · have : r.cvFaceContent fi = r.faces[fi].2.2 := by
            simp [Record.cvFaceContent, List.getElem?_eq_getElem hfi]
          exact (hI.mapsFree g hg₀).2.2 _ (List.getElem_mem hfi) (h.trans this)
    · obtain ⟨b, hb⟩ := (hI.mapsFree g hg₀).2.1 h
      refine ⟨b, ?_⟩
      rw [cupRec_exprs, List.getElem?_append_left hgnl]; exact hb
    · rcases cupRec_content_cases hI hfi (c := c) (fm := fm) (List.mem_map_of_mem hf) with h | ⟨h₁, -⟩
      · omega
      · obtain ⟨f₀, hf₀, he⟩ := List.mem_map.mp h₁
        rw [← he]; exact (hI.mapsFree g hg₀).2.2 f₀ hf₀

include hI hfm hfn in
theorem cupRec_formsNodup : ((r.cupRec fi c fm).forms.map BVForm.node).Nodup ∧
    ((r.cupRec fi c fm).forms.map BVForm.map).Nodup := by
  have hnd : r.forms.Nodup := List.Nodup.of_map _ hI.formsNodup.1
  have hlt := hI.form_lt
  simp only [Record.cupRec, List.map_map]
  constructor
  · refine List.Nodup.map_on (fun a ha b hb he => ?_) hnd
    simp only [Function.comp_apply] at he
    by_cases h₁ : a.node = r.cvFaceContent fi <;> by_cases h₂ : b.node = r.cvFaceContent fi <;>
      simp only [h₁, h₂, ite_true, ite_false, cupForm] at he
    · exact (form_eq_of_node hI hfm hfn ha h₁).trans (form_eq_of_node hI hfm hfn hb h₂).symm
    · have := (hlt b hb).1; omega
    · have := (hlt a ha).1; omega
    · exact List.inj_on_of_nodup_map hI.formsNodup.1 ha hb he
  · refine List.Nodup.map_on (fun a ha b hb he => ?_) hnd
    simp only [Function.comp_apply] at he
    by_cases h₁ : a.node = r.cvFaceContent fi <;> by_cases h₂ : b.node = r.cvFaceContent fi <;>
      simp only [h₁, h₂, ite_true, ite_false, cupForm] at he
    · exact (form_eq_of_node hI hfm hfn ha h₁).trans (form_eq_of_node hI hfm hfn hb h₂).symm
    · have := (hlt b hb).2; omega
    · have := (hlt a ha).2; omega
    · exact List.inj_on_of_nodup_map hI.formsNodup.2 ha hb he

end StepFields

/-! ## The typed fields after one cup -/

section StepTyped

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {fi : ℕ} {c : ℕ × ℕ} {fm : BVForm}
variable (hI : CupInv K Kt r) (hfi : fi < r.faces.length) (hfm : fm ∈ r.forms) (hfn : fm.node = r.cvFaceContent fi)
  {tgt : List Item} {sp : List Item × List Item} (hlc : r.exprLegs K (r.cvFaceContent fi) = some ([], tgt))
  (hsp : splitItems r.program c.1 tgt = some sp)

include hI hfm hfn hlc in
/-- The map of the form of the content has its target items. -/
theorem fm_map_legs : ∃ src, r.exprLegs K fm.map = some (src, tgt) := by
  obtain ⟨src, tgt₀, h₁, h₂⟩ := hI.formItems fm hfm
  rw [hfn, hlc] at h₁
  cases h₁
  exact ⟨src, h₂⟩

include hI hfi hfm hfn hlc hsp in
theorem cupRec_formItems : ∀ g ∈ (r.cupRec fi c fm).forms, ∃ src tgt, (r.cupRec fi c fm).exprLegs K g.node =
    some ([], tgt) ∧ (r.cupRec fi c fm).exprLegs K g.map = some (src, tgt) := by
  intro g hg
  rcases cupRec_form_cases hg with rfl | ⟨hg₀, -⟩
  · obtain ⟨src, hsrc⟩ := fm_map_legs hI hfm hfn hlc
    refine ⟨src, sp.1 ++ [Item.node c.2 false, Item.node c.2 true] ++ sp.2, ?_, ?_⟩
    · simp only [cupForm]; rw [cupRec_exprLegs_second hI hfi, hlc]; simp [hsp]
    · simp only [cupForm]; rw [cupRec_exprLegs_first hI hfm, hsrc]; simp [hsp]
  · obtain ⟨src, t, h₁, h₂⟩ := hI.formItems g hg₀
    exact ⟨src, t, by rw [cupRec_exprLegs_lt K (hI.form_lt g hg₀).1, h₁],
      by rw [cupRec_exprLegs_lt K (hI.form_lt g hg₀).2, h₂]⟩

include hI hfm hfn in
theorem cupRec_formsInBanks : ∀ g ∈ (r.cupRec fi c fm).forms, (∀ N, g.right = some N → K.bank true (K.wire N)) ∧
    ∀ N, g.left = some N → K.bank false (K.wire N) := by
  intro g hg
  rcases cupRec_form_cases hg with rfl | ⟨hg₀, -⟩
  · exact hI.formsInBanks fm hfm
  · exact hI.formsInBanks g hg₀

include hI hfm hfn hlc hsp in
/-- The cut of the target of the map of the content at the letter of the cup. -/
theorem fm_map_tgt : ∃ Y₁ Y₂ : Word, (nodeValue K r fm.map).tgt = Y₁ ++ Y₂ ∧ Y₁.length = c.1 ∧
    (nodeValue K r fm.node).tgt = Y₁ ++ Y₂ := by
  obtain ⟨src, hsrc⟩ := fm_map_legs hI hfm hfn hlc
  obtain ⟨hcut, hlen⟩ := splitItems_spec' r.program c.1 tgt sp hsp
  obtain ⟨s₁, t₁, e₁, -, w₁, -⟩ := hI.typed fm.map (hI.form_lt fm hfm).2
  obtain ⟨s₂, t₂, e₂, -, w₂, -⟩ := hI.typed fm.node (hI.form_lt fm hfm).1
  rw [hsrc] at e₁
  rw [hfn, hlc] at e₂
  cases e₁; cases e₂
  refine ⟨itemsWord r.program sp.1, itemsWord r.program sp.2, ?_, hlen, ?_⟩
  · rw [← w₁, hcut]; simp [itemsWord]
  · rw [← w₂, hcut]; simp [itemsWord]

include hI hfi hfm hfn hlc hsp in
theorem cupRec_formsGen {letters : List ℕ} (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hon : MagicBlocks.OnWord letters (r.program.word c.2)) :
    ∀ g ∈ (r.cupRec fi c fm).forms, K.gen (nodeValue K (r.cupRec fi c fm) g.map).src
      (nodeValue K (r.cupRec fi c fm) g.map).tgt (nodeValue K (r.cupRec fi c fm) g.map).f := by
  intro g hg
  rcases cupRec_form_cases hg with rfl | ⟨hg₀, -⟩
  · obtain ⟨Y₁, Y₂, h₁, h₂, -⟩ := fm_map_tgt hI hfm hfn hlc hsp
    simp only [cupForm]
    rw [cupRec_nodeValue_first hI hfm, ← h₂]
    exact M.cup hon h₁ (hI.formsGen fm hfm)
  · rw [cupRec_nodeValue_lt K (hI.form_lt g hg₀).2]
    exact hI.formsGen g hg₀

include hI in
theorem cupRec_exprTyped (hK : K.DetachedLocal) : (r.cupRec fi c fm).ExprTyped K := by
  refine exprTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ cupRec_extends hI.exprTyped hI.exprBackward
    fun i hi hold => ?_
  rcases cupRec_new_cases hi hold with rfl | rfl
  · exact ⟨_, _, _, cupRec_getElem_first _⟩
  · exact ⟨_, _, _, cupRec_getElem_second _⟩

include hI in
theorem cupRec_fixedArity : ∀ e ∈ (r.cupRec fi c fm).exprs, match e with
    | .fixed _ s g => (legWord (r.cupRec fi c fm).program s).length +
        (legWord (r.cupRec fi c fm).program g).length ≤ K.arity
    | .fixedMap _ s g => (legWord (r.cupRec fi c fm).program s).length +
        (legWord (r.cupRec fi c fm).program g).length ≤ K.arity
    | _ => True :=
  fixedArity_extend cupRec_extends hI.exprsBelow hI.fixedArity cupRec_exprs fun e he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial

include hI hfi hfm hfn hlc hsp in
theorem cupRec_typed (hK : K.DetachedLocal) (hp : c.2 < r.program.length) : (r.cupRec fi c fm).WellTyped K := by
  refine wellTyped_extend ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩ cupRec_extends fun i hold hi => ?_
  have hm := (hI.form_lt fm hfm).2
  have hcl := hI.faceContent_lt hfi
  rcases cupRec_new_cases hi hold with rfl | rfl
  · obtain ⟨src, hsrc⟩ := fm_map_legs hI hfm hfn hlc
    obtain ⟨s₁, t₁, e₁, w₁, w₂, hon⟩ := hI.typed fm.map hm
    rw [hsrc] at e₁; cases e₁
    exact wellTyped_placeCup_at (r := r.cupRec fi c fm) hi (cupRec_getElem_first _) hm hp
      (by rw [cupRec_exprLegs_lt K hm]; exact hsrc) (by rw [cupRec_nodeValue_lt K hm]; exact w₁)
      (by rw [cupRec_nodeValue_lt K hm]; exact w₂) hon hsp
  · obtain ⟨s₁, t₁, e₁, w₁, w₂, hon⟩ := hI.typed _ hcl
    rw [hlc] at e₁; cases e₁
    exact wellTyped_placeCup_at (r := r.cupRec fi c fm) hi (cupRec_getElem_second _) (by omega) hp
      (by rw [cupRec_exprLegs_lt K hcl]; exact hlc) (by rw [cupRec_nodeValue_lt K hcl]; exact w₁)
      (by rw [cupRec_nodeValue_lt K hcl]; exact w₂) hon hsp

include hI hfi hfm hfn hlc hsp in
theorem cupRec_formsSound {letters : List ℕ} (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (hon : MagicBlocks.OnWord letters (r.program.word c.2)) : (r.cupRec fi c fm).FormsSound K Kt := by
  rw [formsSound_iff]
  refine ⟨fun g hg => ?_, fun f hf => ?_⟩
  · rcases cupRec_form_cases hg with rfl | ⟨hg₀, -⟩
    · obtain ⟨Y₁, Y₂, h₁, h₂, h₃⟩ := fm_map_tgt hI hfm hfn hlc hsp
      have := formSound_placeCup hdim PL ((formsSound_iff K Kt r).mp hI.sound |>.1 fm hfm) c.2 hon h₃
        (h₁.trans h₃.symm)
      rw [h₂, hfn] at this
      exact this
    · exact (((formsSound_iff K Kt r).mp hI.sound |>.1 g hg₀).pushExpr _).pushExpr _
  · rcases cupRec_content_cases hI hfi (c := c) (fm := fm) (List.mem_map_of_mem hf) with h | ⟨h₁, h₂⟩
    · exact ⟨cupForm r fm, cupForm_mem hfm hfn, by rw [h]; rfl⟩
    · obtain ⟨f₀, hf₀, he⟩ := List.mem_map.mp h₁
      obtain ⟨g, hg, hgn⟩ := hI.sound.2 f₀ hf₀
      exact ⟨g, old_form_mem hg (by rw [hgn, he]; exact h₂), by rw [hgn, he]⟩

end StepTyped

/-! ## The nodes below after one cup -/

section StepBelow

variable {K : RecordKit} {Kt : OpenKit} {r : Record} {fi : ℕ} {c : ℕ × ℕ} {fm : BVForm}
variable (hI : CupInv K Kt r) (hfi : fi < r.faces.length) (hfm : fm ∈ r.forms) (hfn : fm.node = r.cvFaceContent fi)

include hI in
theorem cupRec_below_old {u : ℕ} (hu : u < r.exprs.length) :
    (r.cupRec fi c fm).below ((r.cupRec fi c fm).exprs.length + 1) u = r.below (r.exprs.length + 1) u := by
  rw [cvBelow_extend_eq cupRec_exprs hI.exprBackward _ u hu]
  exact cvBelow_stable r hI.exprBackward u _ _ (by rw [cupRec_length]; omega) (by omega)

include hI hfm in
theorem cupRec_below_first :
    (r.cupRec fi c fm).below ((r.cupRec fi c fm).exprs.length + 1) r.exprs.length =
      r.exprs.length :: r.below (r.exprs.length + 1) fm.map := by
  have hm := fm_map_lt hI hfm
  rw [cupRec_length, Record.below.eq_2]
  have e : (r.cupRec fi c fm).exprs.getD r.exprs.length (.cup 0) = .placeCup c.2 fm.map c.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [cupRec_length]; omega), cupRec_getElem_first]
  rw [e]
  simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [cvBelow_extend_eq cupRec_exprs hI.exprBackward _ _ hm]
  congr 1
  exact cvBelow_stable r hI.exprBackward _ _ _ (by omega) (by omega)

include hI hfi in
theorem cupRec_below_second :
    (r.cupRec fi c fm).below ((r.cupRec fi c fm).exprs.length + 1) (r.exprs.length + 1) =
      (r.exprs.length + 1) :: r.below (r.exprs.length + 1) (r.cvFaceContent fi) := by
  have hm := hI.faceContent_lt hfi
  rw [cupRec_length, show r.exprs.length + 2 + 1 = (r.exprs.length + 2) + 1 by rfl, Record.below.eq_2]
  have e : (r.cupRec fi c fm).exprs.getD (r.exprs.length + 1) (.cup 0) = .placeCup c.2 (r.cvFaceContent fi) c.1 := by
    rw [List.getD_eq_getElem _ _ (by rw [cupRec_length]; omega), cupRec_getElem_second]
  rw [e]
  simp only [ENode.refs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [cvBelow_extend_eq cupRec_exprs hI.exprBackward _ _ hm]
  congr 1
  exact cvBelow_stable r hI.exprBackward _ _ _ (by omega) (by omega)

include hI hfm hfn in
theorem cupRec_maps {j : ℕ} (hj : j < r.forms.length) (hjf : r.forms[j] = fm) :
    (r.cupRec fi c fm).forms.map BVForm.map = (r.forms.map BVForm.map).set j r.exprs.length := by
  have hnd : r.forms.Nodup := List.Nodup.of_map _ hI.formsNodup.1
  refine List.ext_getElem (by simp [Record.cupRec]) fun k h₁ h₂ => ?_
  simp only [Record.cupRec, List.getElem_map, List.getElem_set]
  by_cases hk : j = k
  · subst hk; simp [hjf, hfn, cupForm]
  · have hne : r.forms[k]'(by simpa [Record.cupRec] using h₁) ≠ fm := by
      intro e
      apply hk
      exact ((List.Nodup.getElem_inj_iff hnd).mp (e.trans hjf.symm)).symm
    have hn : (r.forms[k]'(by simpa [Record.cupRec] using h₁)).node ≠ r.cvFaceContent fi := fun e =>
      hne (form_eq_of_node hI hfm hfn (List.getElem_mem _) e)
    simp [hk, hn]

include hI hfi hfm hfn in
theorem cupRec_belowSep : (r.cupRec fi c fm).BelowSep := by
  have hm := fm_map_lt hI hfm
  have hcl := hI.faceContent_lt hfi
  have hB := hI.exprBackward
  have hbl := cvBelow_lt r hB (r.exprs.length + 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [cupRec_contents]
    have hl : fi < (r.faces.map fun f => f.2.2).length := by simpa using hfi
    have hLfi : (r.faces.map fun f => f.2.2)[fi] = r.cvFaceContent fi := by
      simp [Record.cvFaceContent, List.getElem?_eq_getElem hfi]
    refine cv_nodup_flatMap_set hl hI.contentsFree.1 hI.belowSep.1 (fun u hu _ => ?_) ?_ ?_
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      exact cupRec_below_old hI (hI.content_lt f hf)
    · rw [hLfi]; exact cupRec_below_second hI hfi
    · intro h
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hu
      have := hbl _ (hI.content_lt f hf) _ hx
      omega
  · obtain ⟨j, hj, hjf⟩ := List.getElem_of_mem hfm
    rw [cupRec_maps hI hfm hfn hj hjf]
    have hl : j < (r.forms.map BVForm.map).length := by simpa using hj
    refine cv_nodup_flatMap_set hl hI.formsNodup.2 hI.belowSep.2.1 (fun u hu _ => ?_) ?_ ?_
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
      exact cupRec_below_old hI (hI.form_lt g hg).2
    · simp only [List.getElem_map, hjf]; exact cupRec_below_first hI hfm
    · intro h
      obtain ⟨u, hu, hx⟩ := List.mem_flatMap.mp h
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
      have := hbl _ (hI.form_lt g hg).2 _ hx
      omega
  · intro f hf g hg hgn y hy hy'
    rcases cupRec_content_cases hI hfi (c := c) (fm := fm) (List.mem_map_of_mem hf) with h | ⟨h₁, h₂⟩ <;>
      rcases cupRec_form_cases hg with rfl | ⟨hg₀, hgc⟩
    · exact hgn (by rw [h]; rfl)
    · have hgm := (hI.form_lt g hg₀).2
      rw [h, cupRec_below_second hI hfi] at hy
      rw [cupRec_below_old hI hgm] at hy'
      rcases List.mem_cons.mp hy with rfl | hy
      · have := hbl _ hgm _ hy'; omega
      · have hc : r.cvFaceContent fi = r.faces[fi].2.2 := by
          simp [Record.cvFaceContent, List.getElem?_eq_getElem hfi]
        rw [hc] at hy hgc
        exact hI.belowSep.2.2 _ (List.getElem_mem hfi) g hg₀ hgc y hy hy'
    · obtain ⟨f₀, hf₀, he⟩ := List.mem_map.mp h₁
      have hx := hI.content_lt f₀ hf₀
      rw [← he, cupRec_below_old hI hx] at hy
      simp only [cupForm] at hy'
      rw [cupRec_below_first hI hfm] at hy'
      rcases List.mem_cons.mp hy' with rfl | hy'
      · have := hbl _ hx _ hy; omega
      · exact hI.belowSep.2.2 f₀ hf₀ fm hfm (by rw [hfn, he]; exact fun e => h₂ e.symm) y hy hy'
    · obtain ⟨f₀, hf₀, he⟩ := List.mem_map.mp h₁
      have hx := hI.content_lt f₀ hf₀
      rw [← he, cupRec_below_old hI hx] at hy
      rw [cupRec_below_old hI (hI.form_lt g hg₀).2] at hy'
      exact hI.belowSep.2.2 f₀ hf₀ g hg₀ (by rw [he]; exact hgn) y hy hy'

end StepBelow

/-! ## The step keeps the invariants -/

section StepMain

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {fi : ℕ} {c : ℕ × ℕ}

/-- **One cup keeps the invariants of the expressions and the forms**, when it fits the content (an item boundary at
its letter), on a word of the listed letters, and the maps of the forms stay in a class closed under the rules. -/
theorem CupInv.cupStep (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) (hI : CupInv K Kt r)
    (hfi : fi < r.faces.length) (hfit : CupFits K r fi c) (hon : MagicBlocks.OnWord letters (r.program.word c.2)) :
    CupInv K Kt (r.cupStep fi c) := by
  obtain ⟨fm, hfm, hfn, hfd⟩ := hI.content_form hfi
  obtain ⟨hp, tgt, sp, hlc, hsp⟩ := hfit
  rw [cupStep_eq_cupRec hfd]
  exact ⟨hI.backward, cupRec_exprsBelow hI hp, cupRec_exprLinear hI hfi hfm, cupRec_exprBackward hI hfi hfm,
    cupRec_contentsFree hI hfi hfm, cupRec_mapsFree hI hfi hfm hfn, cupRec_formsNodup hI hfm hfn,
    cupRec_formItems hI hfi hfm hfn hlc hsp, cupRec_formsInBanks hI hfm hfn,
    cupRec_formsGen hI hfi hfm hfn hlc hsp M hon, cupRec_exprTyped hI hK, cupRec_fixedArity hI,
    cupRec_typed hI hfi hfm hfn hlc hsp hK hp, cupRec_belowSep hI hfi hfm hfn,
    cupRec_formsSound hI hfi hfm hfn hlc hsp hdim PL hon⟩

/-- **What one cup changes**: the program, the darts and the entries of the faces stay; two nodes are appended; the
content of the face at `fi` becomes the last of them, with the target items of the old content with the items of the
cup inserted at the cut, and the old value with the cup inserted; the other contents stay. -/
theorem cupStep_facts (K : RecordKit) (hI : CupInv K Kt r) (hfi : fi < r.faces.length) {tgt : List Item}
    {sp : List Item × List Item} (hlc : r.exprLegs K (r.cvFaceContent fi) = some ([], tgt))
    (hsp : splitItems r.program c.1 tgt = some sp) :
    (r.cupStep fi c).program = r.program ∧ (r.cupStep fi c).graph = r.graph ∧
      (r.cupStep fi c).vertexTrees = r.vertexTrees ∧ (r.cupStep fi c).stretches = r.stretches ∧
      (r.cupStep fi c).q = r.q ∧
      (r.cupStep fi c).faces.map (fun f => (f.1, f.2.1)) = r.faces.map (fun f => (f.1, f.2.1)) ∧
      (∃ new : List ENode, (r.cupStep fi c).exprs = r.exprs ++ new ∧ new.length = 2) ∧
      (r.cupStep fi c).cvFaceContent fi = r.exprs.length + 1 ∧
      (∀ k, k ≠ fi → (r.cupStep fi c).cvFaceContent k = r.cvFaceContent k) ∧
      (r.cupStep fi c).exprLegs K (r.exprs.length + 1) =
        some ([], sp.1 ++ [Item.node c.2 false, Item.node c.2 true] ++ sp.2) ∧
      nodeValue K (r.cupStep fi c) (r.exprs.length + 1) =
        NVal.insertOut c.1 (NVal.cupOf (r.program.word c.2)) (nodeValue K r (r.cvFaceContent fi)) ∧
      ∀ i < r.exprs.length, nodeValue K (r.cupStep fi c) i = nodeValue K r i ∧
        (r.cupStep fi c).exprLegs K i = r.exprLegs K i := by
  obtain ⟨fm, hfm, hfn, hfd⟩ := hI.content_form hfi
  rw [cupStep_eq_cupRec hfd]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ⟨_, cupRec_exprs, rfl⟩, ?_, fun k hk => ?_, ?_, cupRec_nodeValue_second hI hfi K,
    fun i hi => ⟨cupRec_nodeValue_lt K hi, cupRec_exprLegs_lt K hi⟩⟩
  · show (r.faces.modify fi _).map _ = _
    refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_modify]
    split <;> simp_all
  · show ((r.faces.modify fi _).getD fi _).2.2 = _
    simp [List.getElem?_eq_getElem hfi]
  · show ((r.faces.modify fi _).getD k _).2.2 = ((r.faces).getD k _).2.2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_modify_ne _ _ (Ne.symm hk)]
  · rw [cupRec_exprLegs_second hI hfi, hlc]; simp [hsp]

end StepMain

end SymPlGH.Paper.Section14Record
